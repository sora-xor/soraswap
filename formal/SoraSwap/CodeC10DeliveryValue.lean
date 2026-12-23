/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DeliverySchema
import SoraSwap.CodeC10ChildRequest

/-! All result leaves in this bundle are TLV pointers. Capture the
complete envelope, including its tag and marked digest. The word source
can be a completed child packet or a caller's live result table. -/
namespace SoraSwap.CodeC10DeliveryValue
open CodeC10DeliverySchema (Kind)
open CodeC10MemoryPort (ReadPort)
open CodeC10ChildRequest (equalBytes)
open CodeC10ArgumentBytes (slice)
open CodeC10BytePC (Word)
open NoritoChecksum (Bytes)
open IdSyntax (Profile)

def typed (p : Profile) (k : Kind) (raw : Bytes) :=
  match k with
  | .integer => (NumericFrame.parse raw).any fun (x : NumericScalar.Scalar) => x.kind == NumericScalar.Kind.integer
  | .quantity => (NumericFrame.parse raw).any fun (x : NumericScalar.Scalar) => x.kind == NumericScalar.Kind.quantity
  | .account => (IdentifierFrame.parse p raw).any fun (x : Identifier.Id) => Identifier.kind x == Identifier.Kind.account
  | .asset => (IdentifierFrame.parse p raw).any fun (x : Identifier.Id) => Identifier.kind x == Identifier.Kind.asset
  | .blob => (PointerEnvelope.parse raw).any fun (x : Nat × Bytes) => x.1 == 6

def Canonical (p : Profile) (k : Kind) (raw : Bytes) : Prop :=
  match k with
  | .integer => ∃ x, NumericScalar.Valid x ∧ x.kind = .integer ∧ NumericFrame.envelope x = raw
  | .quantity => ∃ x, NumericScalar.Valid x ∧ x.kind = .quantity ∧ NumericFrame.envelope x = raw
  | .account => ∃ x, Identifier.Valid p x ∧ Identifier.kind x = .account ∧
      IdentifierFrame.envelope x = raw
  | .asset => ∃ x, Identifier.Valid p x ∧ Identifier.kind x = .asset ∧
      IdentifierFrame.envelope x = raw
  | .blob => ∃ bs, PointerEnvelope.Fits 6 bs ∧ PointerEnvelope.wrap 6 bs = raw

-- A single parent allocation fits in at most the entire HEAP.
def pointer (p : Profile) (port : ReadPort) (k : Kind) (w : Word) : Option Bytes := do
  let m := fun i => (port i).getD 0
  let len := 39 + SeedHash.decode (slice m (w.toNat+3) 4)
  guard (len ≤ 0x100000)
  let raw := slice m w.toNat len
  guard (equalBytes port w raw ∧ typed p k raw)
  return raw

abbrev Words := Nat → Option Word

def capture (p : Profile) (port : ReadPort) (read : Words) :
    Nat → List Kind → Option (List Bytes)
  | _,[] => some []
  | i,k::ks => do
    let w ← read i
    let raw ← pointer p port k w
    return raw :: (← capture p port read (i+1) ks)

structure Captured (p : Profile) (port : ReadPort) (read : Words)
    (a : Nat) (ks : List Kind) (xs : List Bytes) : Prop where
  length : xs.length = ks.length
  point : ∀ (i : Nat) k, ks[i]? = some k → ∃ raw w,
    xs[i]? = some raw ∧ read (a+i) = some w ∧
    Canonical p k raw ∧ equalBytes port w raw

variable {p : Profile} {k : Kind} {w : Word} {port : ReadPort} {raw : Bytes}
  {ks : List Kind} {xs : List Bytes} {read : Words} {a : Nat}

theorem checked (ok : typed p k raw) : Canonical p k raw := by
  cases k <;> simp only [typed,Option.any_eq_true,beq_iff_eq] at ok
  · obtain ⟨x,h,t⟩ := ok
    exact ⟨x,(NumericFrame.exact.mp h).1,t,(NumericFrame.exact.mp h).2⟩
  · obtain ⟨x,h,t⟩ := ok
    exact ⟨x,(NumericFrame.exact.mp h).1,t,(NumericFrame.exact.mp h).2⟩
  · obtain ⟨x,h,t⟩ := ok
    exact ⟨x,(IdentifierFrame.exact.mp h).1,t,(IdentifierFrame.exact.mp h).2⟩
  · obtain ⟨x,h,t⟩ := ok
    exact ⟨x,(IdentifierFrame.exact.mp h).1,t,(IdentifierFrame.exact.mp h).2⟩
  · obtain ⟨⟨tag,x⟩,h,rfl⟩ := ok
    exact ⟨x,(PointerEnvelope.exact.mp h).1,(PointerEnvelope.exact.mp h).2⟩

theorem loaded (ok : pointer p port k w = some raw) :
    Canonical p k raw ∧ equalBytes port w raw := by
  simp only [pointer,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,_,_,valid,rfl⟩ := ok
  simp [guard] at valid
  exact ⟨checked valid.2,valid.1⟩

theorem captured (ok : capture p port read a ks = some xs) : Captured p port read a ks xs := by
  induction ks generalizing a xs with
  | nil =>
    cases Option.some.inj ok
    exact ⟨rfl,by simp⟩
  | cons k ks ih =>
    simp only [capture,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨v,h,b,g,tail,done,rfl⟩ := ok
    have rest := ih done
    refine ⟨congrArg Nat.succ rest.length,?_⟩
    intro i t atIndex
    cases i with
    | zero =>
      cases Option.some.inj atIndex
      exact ⟨b,v,rfl,h,loaded g⟩
    | succ i =>
      obtain ⟨raw,w,pos,seen,valid⟩ := rest.point i _ atIndex
      exact ⟨raw,w,pos,by rwa [show a+i.succ = a+1+i by omega],valid⟩

end SoraSwap.CodeC10DeliveryValue
