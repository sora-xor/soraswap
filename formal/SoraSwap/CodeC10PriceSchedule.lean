/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10PriceWire

/-! Successful ordinary principal syscalls on the production host.
The conservative path probes each declared register independently.
The scoped transfer has a typed preflight and a fixed quote. -/
namespace SoraSwap.CodeC10PriceSchedule
open CodeC10PriceWire (Quoted Here Match quoted payload matchLength)
open CodeC10GuestConfidentiality (slots)
open CodeC10PrincipalValue (Context)
open CodeC10PrincipalFrame (Frame fields inputs issue)
open CodeC10HostFrame (Word Request)
open CodeC10GuestQueue (Window)
open CodeC10HostQueue (Instruction Pricing issued)
open CodeC10ReturnGas (maximum)
open CodeC10MemoryPort (Space Same)
open CodeC10CallInspect (Outside)

variable {n : Nat}

def meter : Instruction n → Option Nat
  | .register .. => some 200
  | .mint .. | .burn .. => some 150
  | .move .. => some 180
  | _ => none

def production (p : Pricing n) := {p with gas := meter}

def fee : Nat → Nat
  | 0x20 => 200
  | 0x22 | 0x23 => 150
  | 0x2c => 180
  | _ => 0

def bytes (a : Frame) (w : Window) :=
  ((slots w.id).map fun i => payload a (w.regs i)).sum

def reserve (amount : Nat) :=
  min maximum (min maximum (4096 + min maximum (64 * amount)) +
    min maximum (4 * (0x10000 + 0x8000)))

structure Price where
  quoted : Nat
  actual : Nat
  deriving DecidableEq, Repr

def schedule (a : Frame) (w : Window) : Price :=
  ⟨if w.id = 0x2c then 180 else reserve (bytes a w),fee w.id⟩

def check (c : Context n) (a : Frame) (w : Window) : Option Price := do
  let _ ← issue c a w
  return schedule a w

def V1 (a : Frame) (w : Window) (i t : Nat) :=
  Quoted a (w.regs i) t (payload a (w.regs i))

def Skip (a : Frame) (x : Word) :=
  x.toNat < 48 ∧ payload a x = 0 ∧ ∀ k, ¬ Here a x k

def Probes (a : Frame) (w : Window) :=
  let q := V1 a w
  (w.id = 0x20 ∧ q 10 2 ∧ q 11 6 ∧ Skip a (w.regs 12) ∧ Skip a (w.regs 13) ∧ q 14 8) ∨
  ((w.id = 0x22 ∨ w.id = 0x23) ∧ q 10 1 ∧ q 11 2 ∧ q 12 16) ∨
  (w.id = 0x2c ∧ q 10 1 ∧ q 11 1 ∧ q 12 2 ∧ q 13 16 ∧ w.regs 14 = 0)

variable {a b : Frame} {w : Window} {c : Context n} {r : Request n} {v : Price} {u : Space}

theorem probes (ok : fields c a w r) : Probes a w ∧
    meter (issued r.op (r.home.getD "")) = some (fee w.id) := by
  rcases r with ⟨⟨coin,op⟩,home,ds⟩
  cases op <;> simp only [fields] at ok
  case registerOnce =>
    obtain ⟨_,id,asset,sale,spec,once,d,_,domain⟩ := ok
    refine ⟨.inl ⟨id,quoted asset,quoted sale,?_,?_,quoted domain⟩,by rw [id]; rfl⟩
    · rw [spec]; exact ⟨by decide,CodeC10PriceWire.scalar (by decide)⟩
    · rw [once]; exact ⟨by decide,CodeC10PriceWire.scalar (by decide)⟩
  case mint =>
    obtain ⟨_,id,_,who,asset,amount⟩ := ok
    exact ⟨.inr (.inl ⟨.inl id,quoted who,quoted asset,quoted amount⟩),by rw [id]; rfl⟩
  case burn =>
    obtain ⟨_,id,_,who,asset,amount⟩ := ok
    exact ⟨.inr (.inl ⟨.inr id,quoted who,quoted asset,quoted amount⟩),by rw [id]; rfl⟩
  case transfer =>
    obtain ⟨_,id,_,src,dst,asset,amount,zero⟩ := ok
    exact ⟨.inr (.inr ⟨id,quoted src,quoted dst,quoted asset,quoted amount,zero⟩),by rw [id]; rfl⟩

theorem limited (ok : Probes a w) (notMove : w.id ≠ 0x2c) : bytes a w ≤ 891 := by
  rcases ok with ⟨id,x,y,p,q,z⟩|⟨id,x,y,z⟩|move
  · rw [bytes,id,show slots 0x20 = [10,11,12,13,14] by rfl]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,p.2.1,q.2.1]
    have left := x.length
    have mid := y.length
    have right := z.length
    change payload a (w.regs 10) + (payload a (w.regs 11) + (0 + (0 + (payload a (w.regs 14) + 0)))) ≤ 891
    omega
  · have left := x.length
    have mid := y.length
    have right := z.length
    rcases id with h|h <;> rw [bytes,h] <;>
      change payload a (w.regs 10) + (payload a (w.regs 11) + (payload a (w.regs 12) + 0)) ≤ 891 <;> omega
  · exact False.elim (notMove move.1)

def Exact (a : Frame) (w : Window) (v : Price) :=
  Probes a w ∧ v.actual = fee w.id ∧
  v.quoted = (if w.id = 0x2c then 180 else 397312 + 64 * bytes a w) ∧
  0 < v.actual ∧ v.actual ≤ v.quoted ∧ v.quoted ≤ 454336

theorem exact (ok : Probes a w) : Exact a w (schedule a w) := by
  refine ⟨ok,rfl,?_⟩
  by_cases h : w.id = 0x2c
  · simp [schedule,h,fee]
  have lim := limited ok h
  have cost : 0 < fee w.id ∧ fee w.id ≤ 200 := by
    rcases ok with ⟨id,_⟩|⟨id,_⟩|⟨id,_⟩
    · rw [id]; decide
    · rcases id with id|id <;> rw [id] <;> decide
    · contradiction
  simp only [schedule,ite_eq_right h,reserve,maximum]
  omega

theorem accepted (ok : check c a w = some v) :
    ∃ r, issue c a w = some r ∧ inputs a w ∧ fields c a w r ∧
      meter (issued r.op (r.home.getD "")) = some v.actual ∧ Exact a w v := by
  obtain ⟨r,got,price⟩ := Option.bind_eq_some_iff.mp ok
  cases Option.some.inj price
  obtain ⟨safe,valid⟩ := CodeC10PrincipalFrame.accepted got
  obtain ⟨seen,charge⟩ := probes valid
  exact ⟨r,got,safe,valid,charge,exact seen⟩

private theorem low {x : Word} (ok : Skip a x) : payload a x = payload b x :=
  ok.2.1.trans (CodeC10PriceWire.scalar (a := b) ok.1).1.symm

theorem matching (eq : Match a b) (ok : Probes a w) :
    schedule a w = schedule b w := by
  rcases ok with ⟨id,x,y,p,q,z⟩|⟨id,x,y,z⟩|⟨id,_⟩
  · simp only [schedule,id,bytes,show slots 0x20 = [10,11,12,13,14] by rfl,
      List.map_cons,List.map_nil,matchLength eq x,matchLength eq y,matchLength eq z,
      low (b := b) p,low (b := b) q]
  · have small : slots w.id = [10,11,12] := by rcases id with id|id <;> rw [id] <;> rfl
    simp only [schedule,bytes,small,List.map_cons,List.map_nil,
      matchLength eq x,matchLength eq y,matchLength eq z]
  · simp [schedule,id]

theorem unchanged (same : Match a b) (ok : issue c a w = issue c b w) :
    check c a w = check c b w := by
  rw [check,check,← ok]
  cases h : issue c a w with
  | none => simp only [bind,Option.bind_none]
  | some r =>
    have seen := (probes (CodeC10PrincipalFrame.accepted h).2).1
    rw [matching same seen]

theorem hidden (same : Outside a.target.labels a.space u) :
    check c a w = check c {a with space := u} w :=
  unchanged (CodeC10PriceWire.privateMatch same) (CodeC10PrincipalFrame.insensitive same)

theorem stale (same : Same a.space u) :
    check c a w = check c {a with space := u} w := by
  refine unchanged (CodeC10PriceWire.staleMatch same) ?_
  rw [issue,issue,CodeC10PrincipalFrame.stale (u := u) same]

end SoraSwap.CodeC10PriceSchedule
