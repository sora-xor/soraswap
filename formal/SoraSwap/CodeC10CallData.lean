/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10CallOwner

/-! Protect every slot, including the optional inline Boolean, then
follow every numeric pointer in table order. Share the actual typed
capture and register bank with charge calculation. -/
namespace SoraSwap.CodeC10CallData
open CodeC10Image (File)
open CodeC10CallOwner (Address pointer address)
open CodeC10CallInspect (span permitted Outside)
open CodeC10MemoryPort (Space fetch single Same)
open CodeC10MemoryView (Frames)
open CodeC10Region (Region inside EqualOn)
open CodeC10ReturnAccess (Public clear clean)
open CodeC10ChildCapture (Tape Captured capture Accessible)
open CodeC10ChildSchema (Spec)
open CodeC10BytePC (Word)
open NumericScalar (Scalar)
open NumericFrame (envelope)

def table (h : Nat) (zs : List Region) (fs : Frames) (a n : Nat) :=
  if n = 0 then a == 0 else
    decide (a % 8 = 0 ∧ 0x100000 ≤ a ∧ a+8*n ≤ h ∧ n ≤ 8192) &&
      permitted fs a (8*n) && clear zs (span a (8*n))

def slots (f : File) (h : Nat) (zs : List Region) (p : Space) :
    Nat → List Scalar → Bool
  | _,[] => true
  | a,x::xs =>
    (fetch p a).any (fun w => pointer f h zs p.frames w.toNat (envelope x).length) &&
    slots f h zs p (a+8) xs

def inspect (f : File) (h : Nat) (zs : List Region) (p : Space)
    (a : Nat) (s : Spec) (t : Tape) :=
  table h zs p.frames a s.width && slots f h zs p a t.numbers

def Table (h : Nat) (zs : List Region) (fs : Frames) (a n : Nat) :=
  (n = 0 ∧ a = 0) ∨
  (0 < n ∧ a % 8 = 0 ∧ 0x100000 ≤ a ∧ a+8*n ≤ h ∧ n ≤ 8192 ∧
    permitted fs a (8*n) ∧ Public zs (span a (8*n)))

def At (f : File) (h : Nat) (zs : List Region) (p : Space) (a : Nat) (x : Scalar) :=
  ∃ w, fetch p a = some w ∧ Address f h zs p.frames w.toNat (envelope x).length ∧
    Accessible (single p) w x

structure Checked (f : File) (h : Nat) (zs : List Region) (p : Space)
    (a : Nat) (s : Spec) (t : Tape) : Prop where
  typed : Captured s (single p) (fetch p) a t
  range : Table h zs p.frames a s.width
  words : ∀ i, i < s.width → Public zs (span (a+8*i) 8)
  numbers : ∀ (i : Nat) x, t.numbers[i]? = some x → At f h zs p (a+8*i) x

variable {f : File} {a h i n : Nat} {zs : List Region} {fs : Frames} {p q : Space}
    {xs : List Scalar} {x : Scalar} {s : Spec} {t : Tape}

theorem reserved (ok : table h zs fs a n) : Table h zs fs a n := by
  unfold table at ok
  split at ok
  · exact .inl ⟨by assumption,beq_iff_eq.mp ok⟩
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨align,heap,last,bound⟩,read⟩,vis⟩ := ok
    exact .inr ⟨by omega,align,heap,last,bound,read,clean vis⟩

theorem word (ok : Table h zs fs a n) (lt : i < n) : Public zs (span (a+8*i) 8) := by
  rcases ok with ⟨rfl,_⟩|⟨_,_,_,_,_,_,pub⟩
  · omega
  intro j hit
  have enclosed : CodeC10Region.contains (span a (8*n)) (span (a+8*i) 8) :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.le_add_right a _),
      decide_eq_true (show a+8*i+8 ≤ a+8*n by omega)⟩
  exact pub j (CodeC10FrameAccess.subset enclosed hit)

theorem point (ok : slots f h zs p a xs) (hit : xs[i]? = some x) :
    ∃ w, fetch p (a+8*i) = some w ∧ Address f h zs p.frames w.toNat (envelope x).length := by
  induction xs generalizing a i with
  | nil => simp at hit
  | cons y ys ih =>
    simp only [slots,Bool.and_eq_true,Option.any_eq_true] at ok
    obtain ⟨⟨w,pos,own⟩,rest⟩ := ok
    cases i with
    | zero =>
      cases Option.some.inj hit
      exact ⟨w,pos,address own⟩
    | succ i =>
      rw [show a+8*i.succ = a+8+8*i by omega]
      exact ih rest hit

theorem checked (captured : Captured s (single p) (fetch p) a t)
    (ok : inspect f h zs p a s t) : Checked f h zs p a s t := by
  obtain ⟨tab,read⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨captured,reserved tab,fun _ => word (reserved tab),?_⟩
  intro i x item
  obtain ⟨w,pos,owner⟩ := point read item
  obtain ⟨w',pos',bytes⟩ := captured.numbers i x item
  cases Option.some.inj (pos'.symm.trans pos)
  exact ⟨w,pos,owner,bytes⟩

theorem stable (same : Same p q) : slots f h zs p a xs = slots f h zs q a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [slots,slots,same.frames,CodeC10MemoryPort.loads same,ih]

theorem unchanged (same : Same p q) :
    inspect f h zs p a s t = inspect f h zs q a s t := by
  rw [inspect,inspect,same.frames,stable same]

end SoraSwap.CodeC10CallData
