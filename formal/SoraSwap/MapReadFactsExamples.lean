/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.MapReadFacts

/-! Small witnesses for the hypotheses of the quantified read and credit lemmas. -/
namespace SoraSwap.MapReadFactsExamples
open MapReadFacts

def domain (_ : Bool) := True
def bounded (v : Int) := 0 ≤ v ∧ v ≤ 20
def empty : Column Bool := ⟨fun _ => 0, fun _ => 0⟩
def one : Credit Bool := ⟨false, 1⟩

theorem empty_admitted : Admitted domain bounded empty := by
  simp [Admitted, Valid, empty]

/-- A stored zero and an absent key have the same numeric leaf. -/
theorem nonzero_fallback :
    Admitted domain bounded (credit empty ⟨false,0⟩) ∧
    (get empty false).getD 7 = 7 ∧
    (get (credit empty ⟨false,0⟩) false).getD 7 = 0 ∧
    empty.leaf false = (credit empty ⟨false,0⟩).leaf false := by
  exact ⟨(post_iff.mp (credit_post (a := ⟨false,0⟩) empty_admitted trivial (by
    change 0 ≤ (0 : Int) + 0 ∧ (0 : Int) + 0 ≤ 20
    decide))).2.1, rfl, rfl, rfl⟩

theorem repeated_credits :
    History domain bounded empty [one, ⟨true,7⟩, one]
      (credit (credit (credit empty one) ⟨true,7⟩) one) := by
  have h₁ := credit_post (a := one) empty_admitted trivial (by unfold bounded; decide)
  have h₂ := credit_post (a := ⟨true,7⟩) (post_iff.mp h₁).2.1 trivial (by unfold bounded; decide)
  have h₃ := credit_post (a := one) (post_iff.mp h₂).2.1 trivial (by unfold bounded; decide)
  exact .cons h₁ (.cons h₂ (.cons h₃ (.nil (post_iff.mp h₃).2.1)))

theorem credit_totals :
    (get (credit (credit (credit empty one) ⟨true,7⟩) one) false).getD 0 = 2 ∧
    (get (credit (credit (credit empty one) ⟨true,7⟩) one) true).getD 0 = 7 := by
  constructor
  · exact repeated_credits.read (k := false) trivial
  · exact repeated_credits.read (k := true) trivial

/-- The absent key false violates the zero-leaf invariant. -/
def malformed : Column Bool := ⟨fun _ => 0, fun i => if i then 0 else 9⟩

theorem invalid_intermediate :
    Admitted domain bounded empty ∧
    ¬ Admitted domain bounded malformed ∧
    (get malformed false).getD 0 ≠ malformed.leaf false ∧
    Guarded domain (ReadFacts bounded empty malformed) (Change empty malformed one) ∧
    Guarded domain (ReadFacts bounded malformed empty) (Change malformed empty one) ∧
    ¬ Post domain bounded empty malformed one ∧
    (get empty false).getD 0 ≠ (get empty false).getD 0 + one.delta false + one.delta false := by
  refine ⟨empty_admitted, ?_, by decide, ?_, ?_, ?_, by decide⟩
  · intro h
    have f := (h false trivial).2.1
    exact (by decide : ¬ (malformed.code false = 1 ∨ malformed.leaf false = 0)) f
  · intro i h
    cases i
    · simp [ReadFacts, Valid, malformed] at h
    · rfl
  · intro i h
    cases i
    · simp [ReadFacts, Valid, malformed] at h
    · rfl
  · intro h
    have f := (h false trivial).1.2
    simp [Valid, malformed] at f

/-- Keeping the typed binder is necessary even when every in-domain read is valid. -/
theorem outside_domain :
    Admitted (fun i => i = true) bounded malformed ∧
    Post (fun i => i = true) bounded empty malformed one ∧
    ¬ (∀ i, ReadFacts bounded empty malformed i ∧ Change empty malformed one i) := by
  have ok : Admitted (fun i => i = true) bounded malformed := by
    rintro i rfl
    simp [Valid, malformed]
  refine ⟨ok, ?_, ?_⟩
  · intro i h
    exact ⟨⟨empty_admitted i trivial,ok i h⟩, by subst i; rfl⟩
  · intro h
    have f := (h false).1.2
    simp [Valid, malformed] at f

end SoraSwap.MapReadFactsExamples
