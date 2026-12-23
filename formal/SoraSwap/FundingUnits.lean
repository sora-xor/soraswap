/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FundingIndex

/-! Account for each unit of one fungible balance or supply. This uses
FIFO as an accounting convention. The boundary means the opening on the
input side and the closing on the output side. Row offsets start at zero. -/
namespace SoraSwap.FundingUnits
open FundingPlan (Flow paid received Prefixes total)
open FundingIndex (find size indexed existsAt)

inductive Place where
  | boundary (offset : Nat)
  | row (index offset : Nat)
  deriving DecidableEq, Repr

variable {α : Type} {f : α → Flow} {s t i j k r q : Nat} {xs ys : List α}
    {x y z : Place}

def valid (w : α → Nat) (xs : List α) (b : Nat) : Place → Prop
  | .boundary k => k < b
  | .row i k => ∃ a, xs[i]? = some a ∧ k < w a

def credit (f : α → Flow) (a : α) := (f a).left
def debit (f : α → Flow) (a : α) := (f a).need

def incoming (f : α → Flow) (s : Nat) (xs : List α) : Place → Nat
  | .boundary k => k
  | .row i k => s + (received f (xs.take i) + k)

def outgoing (f : α → Flow) (xs : List α) : Place → Nat
  | .boundary k => paid f xs + k
  | .row i k => paid f (xs.take i) + k

def source (f : α → Flow) (s : Nat) (xs : List α) (r : Nat) : Option Place :=
  if r < s then some (.boundary r)
  else (find (credit f) xs (r-s)).map fun p => .row p.1 p.2

def target (f : α → Flow) (t : Nat) (xs : List α) (r : Nat) : Option Place :=
  match find (debit f) xs r with
  | some (i,k) => some (.row i k)
  | none => if r < paid f xs + t then some (.boundary (r-paid f xs)) else none

theorem origin :
    source f s xs r = some x ↔ valid (credit f) xs s x ∧ incoming f s xs x = r := by
  cases x with
  | boundary k =>
    unfold source
    split <;> simp [valid,incoming,Option.map_eq_some_iff] <;> omega
  | row i k =>
    have eq : ((find (credit f) xs (r-s)).map fun p => Place.row p.1 p.2) = some (.row i k)
        ↔ find (credit f) xs (r-s) = some (i,k) := by simp [Option.map_eq_some_iff]
    unfold source
    split
    · simp [incoming]; omega
    · rw [eq,indexed,valid,incoming]
      change (_ ∧ received f (xs.take i) + k = r-s) ↔ _
      apply and_congr_right; intro _; omega

theorem destination :
    target f t xs r = some y ↔ valid (debit f) xs t y ∧ outgoing f xs y = r := by
  have absent : find (debit f) xs r = none ↔ paid f xs ≤ r := FundingIndex.absent
  cases y with
  | boundary k =>
    unfold target
    cases h : find (debit f) xs r with
    | none =>
      have := absent.mp h
      simp only [valid,outgoing]
      split <;> simp <;> omega
    | some pair =>
      have bound : r < paid f xs := Nat.lt_of_not_ge (fun le => by have eq := absent.mpr le; rw [h] at eq; contradiction)
      simp [valid,outgoing]; omega
  | row i k =>
    change _ ↔ (∃ a, xs[i]? = some a ∧ k < debit f a) ∧ size (debit f) (xs.take i) + k = r
    rw [← indexed]
    unfold target
    cases h : find (debit f) xs r with
    | none => simp
    | some pair => cases pair; simp

theorem supplied : (∃ x, source f s xs r = some x) ↔ r < s + received f xs := by
  unfold source
  split
  · simp; omega
  · have bound : find (credit f) xs (r-s) = none ↔ received f xs ≤ r-s := FundingIndex.absent
    cases h : find (credit f) xs (r-s) with
    | none => have := bound.mp h; simp; omega
    | some p =>
      have : r-s < received f xs := Nat.lt_of_not_ge (fun le => by have eq := bound.mpr le; rw [h] at eq; contradiction)
      simp; omega

theorem assigned : (∃ y, target f t xs r = some y) ↔ r < paid f xs + t := by
  have bound : find (debit f) xs r = none ↔ paid f xs ≤ r := FundingIndex.absent
  unfold target
  cases h : find (debit f) xs r with
  | none => split <;> simp_all
  | some p =>
    have : r < paid f xs := Nat.lt_of_not_ge (fun le => by have eq := bound.mpr le; rw [h] at eq; contradiction)
    simp; omega

/-- Each rank pairs exactly one input with exactly one output. -/
def Assigned (f : α → Flow) (s t : Nat) (xs : List α) (x y : Place) :=
  ∃ r, source f s xs r = some x ∧ target f t xs r = some y

theorem allocation : Assigned f s t xs x y ↔
    valid (credit f) xs s x ∧ valid (debit f) xs t y ∧ incoming f s xs x = outgoing f xs y := by
  constructor
  · rintro ⟨r,a,b⟩
    exact ⟨(origin.mp a).1,(destination.mp b).1,(origin.mp a).2.trans (destination.mp b).2.symm⟩
  · rintro ⟨a,b,h⟩
    exact ⟨_,origin.mpr ⟨a,h⟩,destination.mpr ⟨b,rfl⟩⟩

theorem noReuse (one : Assigned f s t xs x y) (two : Assigned f s t xs x z) : y = z := by
  obtain ⟨r,a,b⟩ := one
  obtain ⟨q,c,d⟩ := two
  have := (origin.mp a).2.symm.trans (origin.mp c).2
  subst q
  exact Option.some.inj (b.symm.trans d)

theorem unambiguous (one : Assigned f s t xs x z) (two : Assigned f s t xs y z) : x = y := by
  obtain ⟨r,a,b⟩ := one
  obtain ⟨q,c,d⟩ := two
  have := (destination.mp b).2.symm.trans (destination.mp d).2
  subst q
  exact Option.some.inj (a.symm.trans c)

theorem used (balance : t + paid f xs = s + received f xs)
    (ok : valid (credit f) xs s x) : ∃ y, Assigned f s t xs x y := by
  have name := (origin (f := f) (s := s) (xs := xs)).mpr ⟨ok,rfl⟩
  have bound := supplied.mp ⟨x,name⟩
  obtain ⟨y,hit⟩ := (assigned (f := f) (t := t) (xs := xs) (r := incoming f s xs x)).mpr (by omega)
  exact ⟨y,_,name,hit⟩

theorem funded (balance : t + paid f xs = s + received f xs)
    (ok : valid (debit f) xs t y) : ∃ x, Assigned f s t xs x y := by
  have name := (destination (f := f) (t := t) (xs := xs)).mpr ⟨ok,rfl⟩
  have bound := assigned.mp ⟨y,name⟩
  obtain ⟨x,hit⟩ := (supplied (f := f) (s := s) (xs := xs) (r := outgoing f xs y)).mpr (by omega)
  exact ⟨x,_,hit,name⟩

end SoraSwap.FundingUnits
