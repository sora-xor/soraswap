/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.NumericBody
import SoraSwap.NumericProbe

/-! Numeric V1 frame admission for any input bytes. An observer
can decline body or decimal work. Compare returned values, collapsing
all errors to none. This is not a trace of rejected work. -/
namespace SoraSwap.NumericStage
open NoritoChecksum (Bytes)
open NumericScalar (Kind Scalar Valid)
open NumericFrame (frame body schema)
open NumericProbe (limbs)

def maximum (k : Kind) := if k = .integer then 108 else 109

def observed (beginBody : Nat → Bool) (probe : Nat → Nat → Bool)
    (k : Kind) (bs : Bytes) : Option Scalar := do
  let raw ← NumericWire.check (schema k) 0 (maximum k) bs
  if beginBody raw.length then
    let x ← NumericBody.fields k raw
    if NumericProbe.check probe x then some x else none
  else none

def decode := observed (fun _ => true) (fun _ _ => true)

variable {bs : Bytes} {x : Scalar} {k : Kind} {beginBody : Nat → Bool} {probe : Nat → Nat → Bool}

theorem bound (ok : Valid x) : 40 + (body x).length ≤ maximum x.kind := by
  have h := Mantissa.length ok.1
  rw [NumericFrame.body_size,maximum]
  split <;> omega

theorem accepted :
    observed beginBody probe k bs = some x ↔
      Valid x ∧ x.kind = k ∧ frame x = bs ∧ beginBody (body x).length ∧
      (0 < x.scale → probe (limbs x.m) x.scale) := by
  have small : maximum k < 256^8 := by cases k <;> decide
  simp only [observed,bind,Option.bind_eq_some_iff,
    NumericWire.accepted (NumericFrame.selector k).2.2 small]
  constructor
  · rintro ⟨raw,⟨_,head⟩,more⟩
    split at more
    · rename_i fee
      simp only [Option.bind_eq_some_iff,NumericBody.read] at more
      obtain ⟨v,⟨_,tag,_,_,bytes⟩,out⟩ := more
      split at out
      · rename_i ok
        cases out
        obtain ⟨valid,charged⟩ := NumericProbe.checked.mp ok
        subst raw k
        exact ⟨valid,rfl,head.symm,fee,charged⟩
      · contradiction
    · contradiction
  · rintro ⟨ok,rfl,rfl,fee,charged⟩
    refine ⟨body x,⟨bound ok,rfl⟩,?_⟩
    rw [ite_eq_left fee]
    exact Option.bind_eq_some_iff.mpr ⟨x,
      NumericBody.read.mpr ⟨ok.1,rfl,ok.2.1,ok.2.2.1,rfl⟩,
      ite_eq_left (NumericProbe.checked.mpr ⟨ok,charged⟩)⟩

theorem exact : decode k bs = some x ↔ Valid x ∧ x.kind = k ∧ frame x = bs := by
  simp [decode,accepted]

theorem same (k : Kind) (bs : Bytes) : decode k bs = NumericFrame.parseFrame k bs := by
  apply Option.ext
  intro x
  rw [exact,NumericFrame.exact_frame]

theorem admissible :
    observed beginBody probe k bs =
      (NumericFrame.parseFrame k bs).filter (fun q =>
        beginBody (body q).length && (decide (q.scale = 0) || probe (limbs q.m) q.scale)) := by
  apply Option.ext
  intro y
  simp only [accepted,Option.filter_eq_some_iff,NumericFrame.exact_frame,Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq]
  by_cases h : y.scale = 0
  · simp [h,and_assoc]
  · simp [h,Nat.pos_of_ne_zero h,and_assoc]

end SoraSwap.NumericStage
