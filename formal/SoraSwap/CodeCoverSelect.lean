/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeCoverQuestions

/-! All replies in a selected frame agree with those used to reduce
its words. Missing policy rows stop in existsCheck before later reads. -/
namespace SoraSwap.CodeCoverSelect
open CodeCoverQuestions
open CodeCoverMachine (Host Path answer)
open CodeCoverSpec (spec)

def select (m : Subject) (f : Answers) := choose f (tree m)

def reply (m : Subject) (f : Answers) : Host :=
  fun v => (ask m v).map f

theorem covers {m : Subject} {seen : Checks} {f : Answers} {t : Tree}
    (ok : check m seen t = true) (agrees : ∀ q b, (q,b) ∈ seen → f q = b) :
    (choose f t).frame = m.frame ∧
    ∀ v ∈ (spec (choose f t)).log, answer (choose f t) v = reply m f v := by
  induction t generalizing seen with
  | leaf p =>
    obtain ⟨frame,all⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨eq_of_beq frame,?_⟩
    simp only [choose,reply]
    intro v mem
    have h := List.all_eq_true.mp all _ mem
    unfold included at h
    split at h <;> try contradiction
    · rename_i _ _ qa ab
      rw [qa,ab]; rfl
    · rename_i q b qa ab
      rw [qa,ab,Option.map_some,agrees q b (List.contains_iff_mem.mp h)]
  | ask q a b left right =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
    rw [choose]
    cases eq : f q
    · simp only [Bool.false_eq_true,ite_false]
      apply right hb
      intro r x hit
      rcases List.mem_cons.mp hit with h|h
      · cases h; exact eq
      · exact agrees _ _ h
    · simp only [ite_true]
      apply left ha
      intro r x hit
      rcases List.mem_cons.mp hit with h|h
      · cases h; exact eq
      · exact agrees _ _ h

theorem answers (m : Subject) {f : Answers} (fixed : f .fixed = true) :
    (select m f).frame = m.frame ∧
    ∀ v ∈ (spec (select m f)).log, answer (select m f) v = reply m f v := by
  apply covers (checked m)
  simp [fixed]

end SoraSwap.CodeCoverSelect
