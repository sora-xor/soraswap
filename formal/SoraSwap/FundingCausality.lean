/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FundingUnits
import SoraSwap.FundingPeak

/-! Debit before credit at every operation, including transfers from an
account to itself. Later operations cannot change a spent unit's source. -/
namespace SoraSwap.FundingCausality
open FundingPlan (Flow paid received Prefixes total)
open FundingUnits (Place source target Assigned incoming outgoing valid debit credit)
open FundingIndex (find)
variable {α : Type} {f : α → Flow} {s t u i j k r h : Nat} {xs ys l : List α}
    {x y : Place} {a : α}

def draw (f : α → Flow) (s : Nat) (xs : List α) (i k : Nat) : Option Place := do
  let a ← xs[i]?
  guard (k < (f a).need)
  let prior := xs.take i
  source f s prior (paid f prior + k)

theorem atRow (cut : xs = l ++ a :: ys) (offset : k < (f a).need) :
    draw f s xs l.length k = source f s l (paid f l + k) := by
  simp [draw,cut,guard,offset]

def Covered (f : α → Flow) (s : Nat) (xs : List α) :=
  ∀ i a, xs[i]? = some a → ∀ k, k < (f a).need → ∃ x, draw f s xs i k = some x

theorem covers : Covered f s xs ↔ (total f xs).need ≤ s := by
  constructor
  · intro enough
    apply Nat.le_of_not_gt
    intro bad
    obtain ⟨l,a,ys,fault⟩ := FundingPeak.first.mp bad
    let k := FundingPlan.close (total f l) s
    obtain ⟨x,funds⟩ := enough l.length a (by simp [fault.cut]) k fault.unpaid
    rw [atRow fault.cut fault.unpaid] at funds
    have bound := FundingUnits.supplied.mp ⟨x,funds⟩
    have balance := FundingPlan.equation fault.before
    unfold k at *
    omega
  · rw [FundingPlan.prefixes]
    intro good i a hit k small
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
    have split := List.take_append_drop i xs
    rw [List.drop_eq_getElem_cons lt,eq] at split
    have before := good _ _ _ split.symm
    have bound : paid f (xs.take i) + k < s + received f (xs.take i) := by omega
    simpa [draw,hit,guard,small] using FundingUnits.supplied.mpr bound

theorem strict (ok : draw f s xs i k = some (.row j h)) : j < i := by
  simp only [draw,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,hit⟩ := ok
  obtain ⟨⟨_,atRow,_⟩,_⟩ := FundingUnits.origin.mp hit
  have bound := (List.getElem?_eq_some_iff.mp atRow).choose
  rw [List.length_take] at bound
  omega

theorem prior (hit : source f s xs r = some x) :
    source f s (xs ++ ys) r = some x := by
  unfold source at *
  split at hit
  · rename_i less; rwa [ite_eq_left less]
  · rename_i enough
    rw [ite_eq_right enough]
    obtain ⟨⟨j,h⟩,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    rw [FundingIndex.stable found]
    rfl

theorem stable (ok : draw f s xs i k = some x) :
    draw f s (xs ++ ys) i k = some x := by
  simp only [draw,bind,Option.bind_eq_some_iff] at ok ⊢
  obtain ⟨a,atRow,v,offset,hit⟩ := ok
  have lt := (List.getElem?_eq_some_iff.mp atRow).choose
  rw [List.getElem?_append_left lt,List.take_append_of_le_length (Nat.le_of_lt lt)]
  exact ⟨a,atRow,v,offset,hit⟩

theorem sound (ok : draw f s xs i k = some x) :
    Assigned f s t xs x (.row i k) := by
  simp only [draw,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨a,atRow,v,offset,hit⟩ := ok
  simp [guard] at offset
  refine ⟨paid f (xs.take i) + k,?_,FundingUnits.destination.mpr ⟨⟨a,atRow,offset⟩,rfl⟩⟩
  simpa using prior (ys := xs.drop i) hit

theorem exact (enough : Covered f s xs) :
    draw f s xs i k = some x ↔ Assigned f s t xs x (.row i k) := by
  refine ⟨sound,fun a => ?_⟩
  obtain ⟨o,atRow,offset⟩ := (FundingUnits.allocation.mp a).2.1
  obtain ⟨y,hit⟩ := enough i o atRow k offset
  rw [FundingUnits.unambiguous (sound hit) a] at hit
  exact hit

theorem disjoint {j h : Nat} (one : draw f s xs i k = some x)
    (two : draw f s xs j h = some x) : i = j ∧ k = h :=
  Place.row.inj (FundingUnits.noReuse (sound (t := 0) one) (sound two))

end SoraSwap.FundingCausality
