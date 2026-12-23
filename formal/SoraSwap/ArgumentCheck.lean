/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ArgumentObject
import SoraSwap.ArgumentHash

/-! Offline reconstruction of the verifier's argument comparison. Its
local digest and the receipt digest must both be the lowercase BLAKE3
encoding. Browser deliveries record the stable preparation field too. -/
namespace SoraSwap.ArgumentCheck

open AssetPayload (Fields encode)
open ArgumentObject (Good bytes read)
open ArgumentHash (text digest hex Conforms)

structure Input where
  raw : Option String
  localHex : String
  argumentHex : String
  stable : Option String
  deriving DecidableEq

def check (x : Input) :=
  (read x.raw).any fun ps =>
    let bs := bytes ps
    decide (bs.length < 2^64) && decide (text bs = x.localHex) &&
    decide (x.localHex = x.argumentHex) && x.stable.all (· == x.argumentHex)

structure Bound (x : Input) (ps : Fields) : Prop where
  good : Good ps
  supplied : encode ps = x.raw
  computed : ∃ result, Conforms (bytes ps) result ∧ hex result = x.localHex
  compared : x.localHex = x.argumentHex
  quote : ∀ h ∈ x.stable, h = x.argumentHex

variable {x y : Input} {ps qs : Fields}

theorem correct : check x = true ↔ ∃ ps, Bound x ps := by
  simp only [check,Option.any_eq_true,ArgumentObject.read_iff,Bool.and_eq_true,
    decide_eq_true_eq,Option.all_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨ps,⟨good,spelling⟩,⟨⟨len,localHash⟩,same⟩,quote⟩
    exact ⟨ps,good,spelling,ArgumentHash.text_conforms.mp ⟨len,localHash⟩,same,quote⟩
  · rintro ⟨ps,good,spelling,trace,same,quote⟩
    exact ⟨ps,⟨good,spelling⟩,⟨ArgumentHash.text_conforms.mpr trace,same⟩,quote⟩

theorem Bound.inputs (ok : Bound x ps) :
    read x.raw = some ps ∧ text (bytes ps) = x.localHex ∧
      text (bytes ps) = x.argumentHex ∧ x.argumentHex.toList.length = 64 := by
  have h := (ArgumentHash.text_conforms.mpr ok.computed).2
  exact ⟨ArgumentObject.read_iff.mpr ⟨ok.good,ok.supplied⟩,h,h.trans ok.compared,
    (h.trans ok.compared) ▸ ArgumentHash.text_length _⟩

theorem Bound.unique (one : Bound x ps) (two : Bound x qs) : ps = qs :=
  Option.some.inj (one.inputs.1.symm.trans two.inputs.1)

theorem Bound.with_payload (ok : check x = true) (readOK : read x.raw = some ps) : Bound x ps := by
  obtain ⟨qs,bound⟩ := correct.mp ok
  cases Option.some.inj (bound.inputs.1.symm.trans readOK)
  exact bound

theorem same (one : Bound x ps) (two : Bound y qs) :
    x.argumentHex = y.argumentHex ↔ digest (bytes ps) = digest (bytes qs) := by
  rw [← one.inputs.2.2.1,← two.inputs.2.2.1,ArgumentHash.text_iff]

theorem alternative (one : Bound x ps) (two : Bound y qs)
    (eq : x.argumentHex = y.argumentHex) :
    ps.Perm qs ∨ (bytes ps ≠ bytes qs ∧ digest (bytes ps) = digest (bytes qs)) := by
  by_cases h : bytes ps = bytes qs
  · exact .inl ((ArgumentObject.canonical one.good two.good).mp h)
  · exact .inr ⟨h,(same one two).mp eq⟩

theorem determined (one : Bound x ps) (two : Bound y qs)
    (payload : x.raw = y.raw) (source : x.stable.isSome = y.stable.isSome) :
    ps = qs ∧ x = y := by
  have spelled := one.inputs.1
  rw [payload,two.inputs.1] at spelled
  cases Option.some.inj spelled
  have localEq := one.inputs.2.1.symm.trans two.inputs.2.1
  have argEq := one.inputs.2.2.1.symm.trans two.inputs.2.2.1
  have stableEq : x.stable = y.stable := by
    cases hx : x.stable <;> cases hy : y.stable <;> simp [hx,hy] at source ⊢
    exact (one.quote _ hx).trans (argEq.trans (two.quote _ hy).symm)
  cases x
  cases y
  simp_all

theorem refused (malformed : read x.raw = none) : check x = false := by
  simp [check,malformed]

theorem disagreement {h : String} (bad : x.stable = some h) (diff : h ≠ x.argumentHex) :
    check x = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨ps,ok⟩ := correct.mp yes
  exact diff (ok.quote _ bad)

end SoraSwap.ArgumentCheck
