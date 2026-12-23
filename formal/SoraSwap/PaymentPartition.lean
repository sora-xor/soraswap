/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BranchIndex

/-!
Recover one choice from each request row given a flat list of events.
The table processes rows backwards, with one cell at every suffix of
the events including the empty suffix. A cell retains a witness only
while that suffix has a unique explanation. Repeated candidates in a
row give the same explanation. Distinct candidates may render alike.
-/
namespace SoraSwap.PaymentPartition
open BranchIndex (Fits)

variable {α β : Type}

def Match (render : α → List β) (rows : List (List α)) (flat : List β) (xs : List α) :=
  Fits rows xs ∧ xs.flatMap render = flat

inductive Verdict (α : Type) where
  | impossible
  | unique (xs : List α)
  | ambiguous

def Exact (P : List α → Prop) : Verdict α → Prop
  | .impossible => ∀ xs, ¬ P xs
  | .unique xs => P xs ∧ ∀ ys, P ys → ys = xs
  | .ambiguous => ∃ xs ys, P xs ∧ P ys ∧ xs ≠ ys

def merge [DecidableEq α] : Verdict α → Verdict α → Verdict α
  | .impossible, b => b
  | a, .impossible => a
  | .unique xs, .unique ys => if xs = ys then .unique xs else .ambiguous
  | _, _ => .ambiguous

def prepend (x : α) : Verdict α → Verdict α
  | .impossible => .impossible
  | .unique xs => .unique (x :: xs)
  | .ambiguous => .ambiguous

variable {P Q : List α → Prop} {a b : Verdict α}

theorem Exact.congr (h : Exact P a) (eq : ∀ xs, P xs ↔ Q xs) : Exact Q a := by
  rwa [← funext fun xs => propext (eq xs)]

theorem multiple (h : Exact P .ambiguous) (sub : ∀ xs, P xs → Q xs) :
    Exact Q .ambiguous := by
  obtain ⟨xs,ys,hx,hy,ne⟩ := h
  exact ⟨xs,ys,sub _ hx,sub _ hy,ne⟩

theorem merged [DecidableEq α] (left : Exact P a) (right : Exact Q b) :
    Exact (fun xs => P xs ∨ Q xs) (merge a b) := by
  cases a with
  | impossible => exact right.congr fun xs => (or_iff_right (left xs)).symm
  | ambiguous =>
    have many := multiple (Q := fun xs => P xs ∨ Q xs) left (fun _ h => .inl h)
    cases b <;> exact many
  | unique xs =>
    cases b with
    | impossible => exact left.congr fun ys => (or_iff_left (right ys)).symm
    | ambiguous => exact multiple right (fun _ h => .inr h)
    | unique ys =>
      rw [merge]
      split
      · subst ys
        exact ⟨.inl left.1,fun zs h => h.elim (left.2 zs) (right.2 zs)⟩
      · exact ⟨xs,ys,.inl left.1,.inr right.1,by assumption⟩

theorem prepended (x : α) (ok : Exact P a) :
    Exact (fun xs => ∃ ys, xs = x :: ys ∧ P ys) (prepend x a) := by
  cases a with
  | impossible =>
    rintro _ ⟨ys,_,h⟩
    exact ok ys h
  | unique xs =>
    refine ⟨⟨xs,rfl,ok.1⟩,?_⟩
    rintro _ ⟨ys,rfl,h⟩
    rw [ok.2 ys h]
  | ambiguous =>
    obtain ⟨xs,ys,hx,hy,ne⟩ := ok
    exact ⟨x::xs,x::ys,⟨xs,rfl,hx⟩,⟨ys,rfl,hy⟩,fun eq => ne (List.cons.inj eq).2⟩

def suffixes : List β → List (List β)
  | [] => [[]]
  | x :: xs => (x :: xs) :: suffixes xs

variable {flat : List β} {i : Nat} {rows : List (List α)} {row : List α}
    {render : α → List β} {xs : List α} {next : Array (Verdict α)}

theorem suffix_at (le : i ≤ flat.length) :
    (suffixes flat)[i]? = some (flat.drop i) := by
  induction flat generalizing i with
  | nil => simp at le; simp [le,suffixes]
  | cons y ys ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih (Nat.le_of_succ_le_succ le)

def Valid (render : α → List β) (rows : List (List α)) (flat : List β)
    (cells : Array (Verdict α)) :=
  ∀ i, i ≤ flat.length → Exact (Match render rows (flat.drop i)) (cells[i]?.getD .impossible)

variable [DecidableEq β]

def advance (next : Array (Verdict α)) (i : Nat) (rest : List β) (x : α) (events : List β) :=
  if events.isPrefixOf rest then prepend x (next[i + events.length]?.getD .impossible)
  else .impossible

theorem advanced (valid : Valid render rows flat next) (le : i ≤ flat.length) (x : α) :
    Exact (fun xs => ∃ ys, xs = x :: ys ∧ Fits rows ys ∧ render x ++ ys.flatMap render = flat.drop i)
      (advance next i (flat.drop i) x (render x)) := by
  unfold advance
  split
  · rename_i yes
    have sub := List.isPrefixOf_iff_prefix.mp yes
    have length := sub.length_le
    rw [List.length_drop] at length
    have tail := valid (i + (render x).length) (by omega)
    obtain ⟨more,eq⟩ := sub
    rw [← List.drop_drop,← eq,List.drop_left] at tail
    exact (prepended x tail).congr (by simp [Match,← eq])
  · rename_i no
    rintro _ ⟨ys,_,_,eq⟩
    exact no (List.isPrefixOf_iff_prefix.mpr ⟨ys.flatMap render,eq⟩)

variable [DecidableEq α]

def cell (choices : List (α × List β)) (next : Array (Verdict α)) (i : Nat) (rest : List β) :=
  choices.foldr (fun pair acc => merge (advance next i rest pair.1 pair.2) acc) .impossible

theorem cell_exact (valid : Valid render rows flat next) (le : i ≤ flat.length) :
    Exact (Match render (row :: rows) (flat.drop i))
      (cell (row.map fun x => (x,render x)) next i (flat.drop i)) := by
  induction row with
  | nil =>
    intro xs
    cases xs <;> simp [Match,Fits]
  | cons x row ih =>
    apply (merged (advanced valid le x) ih).congr
    intro xs
    cases xs <;> simp [Match,Fits] <;> grind

/-- Compute each candidate rendering once per row. All transitions index
    the completed table for the next row, including zero-length matches. -/
def table (render : α → List β) (rows : List (List α)) (flat : List β) :=
  let parts := suffixes flat
  let initial := (parts.map fun rest =>
    if rest.isEmpty then Verdict.unique ([] : List α) else .impossible).toArray
  rows.foldr (fun row next =>
    let choices := row.map fun x => (x,render x)
    (parts.mapIdx (cell choices next)).toArray) initial

theorem table_valid : Valid render rows flat (table render rows flat) := by
  induction rows with
  | nil =>
    intro i le
    simp only [table,List.foldr_nil,List.getElem?_toArray,List.getElem?_map,suffix_at le,
      Option.map_some,Option.getD_some]
    cases flat.drop i with
    | nil =>
      refine ⟨⟨trivial,rfl⟩,?_⟩
      intro xs
      cases xs <;> simp [Match,Fits]
    | cons b bs =>
      intro xs
      cases xs <;> simp [Match,Fits]
  | cons row rows ih =>
    intro i le
    simp only [table,List.foldr_cons,List.getElem?_toArray,List.getElem?_mapIdx,
      suffix_at le,Option.map_some,Option.getD_some]
    exact cell_exact ih le

def classify (render : α → List β) (rows : List (List α)) (flat : List β) :=
  (table render rows flat)[0]?.getD .impossible

theorem classified : Exact (Match render rows flat) (classify render rows flat) := by
  simpa only [List.drop_zero,classify] using
    (table_valid (render := render) (rows := rows) (flat := flat) 0 (Nat.zero_le _))

def possible (render : α → List β) (rows : List (List α)) (flat : List β) :=
  match classify render rows flat with
  | .impossible => false
  | _ => true

def recover (render : α → List β) (rows : List (List α)) (flat : List β) :=
  match classify render rows flat with
  | .unique ys => some ys
  | _ => none

def ambiguous (render : α → List β) (rows : List (List α)) (flat : List β) :=
  match classify render rows flat with
  | .ambiguous => true
  | _ => false

theorem possible_iff : possible render rows flat = true ↔ ∃ xs, Match render rows flat xs := by
  have ok := classified (render := render) (rows := rows) (flat := flat)
  unfold possible
  generalize classify render rows flat = result at ok ⊢
  cases result <;> simp only [Exact] at ok <;> simp <;> grind

theorem unique_iff : recover render rows flat = some xs ↔
    Match render rows flat xs ∧ ∀ ys, Match render rows flat ys → ys = xs := by
  have ok := classified (render := render) (rows := rows) (flat := flat)
  unfold recover
  generalize classify render rows flat = result at ok ⊢
  cases result <;> simp only [Exact] at ok <;> simp <;> grind

theorem ambiguous_iff : ambiguous render rows flat = true ↔
    ∃ xs ys, Match render rows flat xs ∧ Match render rows flat ys ∧ xs ≠ ys := by
  have ok := classified (render := render) (rows := rows) (flat := flat)
  unfold ambiguous
  generalize classify render rows flat = result at ok ⊢
  cases result <;> simp only [Exact] at ok <;> simp <;> grind

end SoraSwap.PaymentPartition
