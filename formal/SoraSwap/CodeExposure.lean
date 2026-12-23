/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeDelivery

/-!
For a fixed operation and equal interpretations of registration literals,
the visible final frame discloses exactly the interpreted selected inputs.
No source opening or equal initial register bank is needed.
-/
namespace SoraSwap.CodeExposure
open CodeCatalog (Card)
open CodeDelivery (Complete Preserves values observe)
open CodePolicy (number Loaded)
open CodeSelection (Algebra)
open CodePublish (Primitives)

variable {α β γ : Type} {x y : Loaded} {c d : Card}
  {a : Algebra α} {p : Primitives α} {v : α → β}
  {b : Algebra γ} {q : Primitives γ} {w : γ → β}

theorem exact (left : Complete x.file c) (right : Complete y.file d)
    (same : c.op = d.op)
    (fixed : CodeIsolation.Fixed ⟨p,a.reg,v⟩ ⟨q,b.reg,w⟩ (number c.op))
    (ha : Preserves c a p v) (hb : Preserves d b q w) :
    observe x.file c a p v = observe y.file d b q w ↔
      (values c a).map v = (values d b).map w := by
  obtain ⟨r,prep,got⟩ := left.selection.operands _ a
  obtain ⟨s,setup,read⟩ := right.selection.operands _ b
  have site := right.publication
  rw [← same] at site read
  have eq := CodeIsolation.exact (x := x) (y := y) (a := ⟨p,r,v⟩) (b := ⟨q,s,w⟩)
    left.publication site fixed
    (by unfold CodeIsolation.Keeps; dsimp; rw [got]; exact ha)
    (by unfold CodeIsolation.Keeps; dsimp; rw [read]; exact hb)
  simp only [CodeIsolation.observe,CodeIsolation.incoming,got,read] at eq
  simpa [values,observe,CodeDelivery.release,prep,setup,← same] using eq

end SoraSwap.CodeExposure
