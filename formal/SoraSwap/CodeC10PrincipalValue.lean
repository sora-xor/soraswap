/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10CallOwner
import SoraSwap.CodeC10GuestConfidentiality

/-! Interpret a principal pointer from the issuing guest's memory.
The public account and asset dictionaries are the ones used for the
source journal. The wire data supplies the identity and quantity. -/
namespace SoraSwap.CodeC10PrincipalValue
open CodeC10HostFrame (Word Value)
open CodeC10MemoryPort (Space Same)
open CodeC10CallInspect (Outside span)
open CodeC10CallOwner (Address pointer address)
open CodeC10Region (Region EqualOn inside)
open CodeC10Image (File)
open CodeC10ArgumentBytes (envelope slice)
open NoritoChecksum (Bytes)
open IdSyntax (Profile)

structure Context (n : Nat) where
  profile : Profile
  chain : UInt16
  account : String → Option (Fin n)
  asset : String → Option Ledger.Asset

variable {n : Nat}

def context (p : Profile) (chain : UInt16) (r : AssetInstruction.Resolution n) : Context n :=
  ⟨p,chain,r.account,r.asset⟩

def sale := PointerEnvelope.wrap 6 (ClientEcho.utf8 "SALE")

def interpret (c : Context n) (raw : Bytes) : Option (Value n) := do
  if raw = sale then return .blob "SALE"
  if let some x := NumericFrame.parse raw then
    guard (x.kind = .quantity)
    return .amount (NumericScalar.units x).toNat
  let y ← IdentifierFrame.parse c.profile raw
  let text := Identifier.text c.chain y
  match y with
  | .account _ => return .account (← c.account text)
  | .asset _ => return .asset (← c.asset text)
  | .domain .. => return .domain text
  | .name _ => none

inductive Meaning (c : Context n) : Bytes → Value n → Prop where
  | display : Meaning c sale (.blob "SALE")
  | amount {x} : NumericScalar.Valid x → x.kind = .quantity →
      0 ≤ x.m → x.scale ≤ 28 →
      Meaning c (NumericFrame.envelope x) (.amount (x.m.toNat * 10^(28-x.scale)))
  | account {bs i} : Identifier.Valid c.profile (.account bs) →
      c.account (Identifier.text c.chain (.account bs)) = some i →
      Meaning c (IdentifierFrame.envelope (.account bs)) (.account i)
  | asset {bs a} : Identifier.Valid c.profile (.asset bs) →
      c.asset (Identifier.text c.chain (.asset bs)) = some a →
      Meaning c (IdentifierFrame.envelope (.asset bs)) (.asset a)
  | domain {a b} : Identifier.Valid c.profile (.domain a b) →
      Meaning c (IdentifierFrame.envelope (.domain a b))
        (.domain (Identifier.text c.chain (.domain a b)))

variable {c : Context n} {f : File} {h : Nat} {zs : List Region} {u v : Space}
    {w : Word} {z : Value n} {raw : Bytes}

theorem canonical (ok : interpret c raw = some z) : Meaning c raw z := by
  unfold interpret at ok
  split at ok
  · subst raw
    cases Option.some.inj ok
    exact .display
  split at ok
  · rename_i x parsed
    obtain ⟨valid,rfl⟩ := NumericFrame.exact.mp parsed
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨_,kind,rfl⟩ := ok
    simp [guard] at kind
    have pos := valid.2.2.2.1 kind
    have unit : (NumericScalar.units x).toNat = x.m.toNat * 10^(28-x.scale) := by
      rw [NumericScalar.units,Int.toNat_mul pos (Int.pow_nonneg (by decide))]
      have pow : (10 : Int)^(28-x.scale) = ↑((10 : Nat)^(28-x.scale)) :=
        (Int.natCast_pow 10 (28-x.scale)).symm
      rw [pow,Int.toNat_natCast]
    rw [unit]
    exact .amount valid kind pos valid.2.1
  · obtain ⟨id,parsed,got⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨valid,rfl⟩ := IdentifierFrame.exact.mp parsed
    cases id with
    | name => contradiction
    | domain => cases Option.some.inj got; exact .domain valid
    | asset =>
      obtain ⟨a,res,r⟩ := Option.bind_eq_some_iff.mp got
      cases Option.some.inj r
      exact .asset valid res
    | account =>
      obtain ⟨i,res,r⟩ := Option.bind_eq_some_iff.mp got
      cases Option.some.inj r
      exact .account valid res

def read (c : Context n) (f : File) (h : Nat) (zs : List Region) (u : Space)
    (w : Word) : Option (Value n) := do
  guard (w ≠ 0 ∧ 48 ≤ f.size ∧ f.size-48 ≤ 0x100000 ∧ 0x100000 ≤ h ∧ h ≤ 0x200000)
  let raw ← envelope u.mem w.toNat
  guard (pointer f h zs u.frames w.toNat raw.length)
  interpret c raw

def Recorded (c : Context n) (f : File) (h : Nat) (zs : List Region) (u : Space)
    (w : Word) (z : Value n) :=
  w ≠ 0 ∧ 48 ≤ f.size ∧ f.size-48 ≤ 0x100000 ∧ 0x100000 ≤ h ∧ h ≤ 0x200000 ∧
  ∃ raw : Bytes, Address f h zs u.frames w.toNat raw.length ∧
    raw.length ≤ 336 ∧ slice u.mem w.toNat raw.length = raw ∧ Meaning c raw z

theorem recorded (ok : read c f h zs u w = some z) : Recorded c f h zs u w z := by
  simp only [read,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,limits,raw,got,_,own,typed⟩ := ok
  simp [guard] at limits own
  obtain ⟨len,here,_⟩ := CodeC10ArgumentBytes.checked.mp got
  exact ⟨limits.1,limits.2.1,by omega,limits.2.2.2.1,limits.2.2.2.2,
    raw,address own,len,here,canonical typed⟩

def Agree (f : File) (h : Nat) (zs : List Region) (u v : Space) :=
  u.frames = v.frames ∧ ∀ a m, Address f h zs u.frames a m → EqualOn (span a m) u.mem v.mem

theorem stable (same : Agree f h zs u v) (ok : read c f h zs u w = some z) :
    read c f h zs v w = some z := by
  simp only [read,bind,Option.bind_eq_some_iff] at ok ⊢
  obtain ⟨_,limits,raw,got,t,own,typed⟩ := ok
  refine ⟨_,limits,raw,?_,t,by rwa [← same.1],typed⟩
  apply CodeC10ArgumentBytes.unchanged got
  intro i lo hi
  simp [guard] at own
  exact same.2 _ _ (address own) i (Bool.and_eq_true_iff.mpr ⟨decide_eq_true lo,decide_eq_true hi⟩)

theorem equal (same : Agree f h zs u v) :
    read c f h zs u = read c f h zs v := by
  have back : Agree f h zs v u := by
    refine ⟨same.1.symm,fun a m seen i hit => ?_⟩
    rw [← same.1] at seen
    exact (same.2 a m seen i hit).symm
  funext w
  cases a : read c f h zs u w with
  | some => exact (stable same a).symm
  | none =>
    cases b : read c f h zs v w with
    | none => rfl
    | some => exact a.symm.trans (stable back b)

theorem hidden (same : Outside zs u v) :
    read c f h zs u = read c f h zs v :=
  equal ⟨same.frames,fun _ _ own => same.on own.1.2.2.2⟩

theorem stale (same : Same u v) :
    read c f h zs u = read c f h zs v := by
  refine equal ⟨same.frames,fun a m own => ?_⟩
  have mem := same.memory
  have legal := own.1.2.2.1
  cases spec : u.frames with
  | nil => rw [spec] at legal; contradiction
  | cons s tail =>
    rw [spec] at legal mem
    exact CodeC10MemoryView.allowed mem legal

end SoraSwap.CodeC10PrincipalValue
