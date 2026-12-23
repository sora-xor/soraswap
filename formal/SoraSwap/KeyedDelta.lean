/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.KeyedImage

/-! An exhaustive comparison across two complete certified table images.
Check the union of old keys, new keys, and writes. Checking only the
first two would silently accept an omitted insertion. -/
namespace SoraSwap.KeyedDelta
open StateRoot (Word Bytes)
open StateJournal (Image Event Valid)
open KeyedImage (Codec Extract Represents)
open KeyedWorld (World root)
open KeyedPages (Safe)

def writes (es : List Event) := es.filterMap fun e => e.write.map Prod.fst

def candidates (a b : Extract) (es : List Event) :=
  a.cells.map Prod.fst ++ b.cells.map Prod.fst ++ writes es

def matchesAt (a b : Extract) (es : List Event) :=
  let final := es.foldl StateJournal.apply a.image
  (candidates a b es).all fun k => decide (b.image k = final k)

def check (schema before after : Word) (c : Codec) (a b : Extract) (es : List Event) :=
  KeyedImage.check schema before c a && KeyedImage.check schema after c b &&
  StateJournal.run (fun k => some (a.image k)) es && matchesAt a b es

structure Verified (c : Codec) (s t : World) (a b : Extract) (es : List Event) : Prop where
  initial : Represents c s a.image
  final : Represents c t b.image
  reads : Valid a.image es
  applied : b.image = es.foldl StateJournal.apply a.image
  unchanged : ∀ k, k ∉ writes es → b.image k = a.image k

variable {k : Bytes} {schema : Word} {c : Codec} {a b : Extract}
  {s t : World} {es : List Event}

theorem untouched (old : Image) (outside : k ∉ writes es) :
    es.foldl StateJournal.apply old k = old k := by
  induction es generalizing old with
  | nil => rfl
  | cons e es ih =>
    have tail : k ∉ writes es := by
      intro mem
      apply outside
      exact List.mem_filterMap.mpr (by
        obtain ⟨x,hx,hit⟩ := List.mem_filterMap.mp mem
        exact ⟨x,List.mem_cons_of_mem _ hx,hit⟩)
    rw [List.foldl_cons,ih _ tail]
    unfold StateJournal.apply
    cases eq : e.write with
    | none => rfl
    | some p =>
      have ne : k ≠ p.1 := by
        rintro rfl
        exact outside (List.mem_filterMap.mpr ⟨e,List.mem_cons_self,by rw [eq]; rfl⟩)
      simp [StateJournal.update,ne]

theorem absent (h : k ∉ a.cells.map Prod.fst) : a.image k = none := by
  cases hit : a.image k with
  | none => rfl
  | some v => exact False.elim (h (List.mem_map.mpr ⟨_,KeyedImage.found hit,rfl⟩))

theorem exhaustive :
    matchesAt a b es = true ↔ b.image = es.foldl StateJournal.apply a.image := by
  simp only [matchesAt,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro ok
    funext k
    by_cases mem : k ∈ candidates a b es
    · exact ok k mem
    · simp only [candidates,List.mem_append,not_or] at mem
      rw [untouched _ mem.2,absent mem.1.1,absent mem.1.2]
  · intro same k _
    exact congrFun same k

theorem checked (codec : c.Faithful) (old : Safe schema s a.pages)
    (new : Safe schema t b.pages)
    (ok : check schema (root schema s) (root schema t) c a b es = true) :
    Verified c s t a b es := by
  simp only [check,Bool.and_eq_true,exhaustive] at ok
  obtain ⟨⟨⟨first,last⟩,ran⟩,same⟩ := ok
  refine ⟨KeyedImage.checked codec old first,KeyedImage.checked codec new last,
    StateJournal.replay (fun _ _ h => Option.some.inj h) ran,same,?_⟩
  intro k outside
  rw [same]
  exact untouched _ outside

theorem split (middle : Extract) (front back : List Event)
    (x : Verified c s t a middle front) {u : World} (y : Verified c t u middle b back) :
    b.image = back.foldl StateJournal.apply (front.foldl StateJournal.apply a.image) ∧
    b.image = (front ++ back).foldl StateJournal.apply a.image := by
  rw [y.applied,x.applied,List.foldl_append]
  exact ⟨rfl,rfl⟩

end SoraSwap.KeyedDelta
