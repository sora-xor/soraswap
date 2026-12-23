/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FundingJournal

/-! A unit keeps its asset and offset as it crosses a transfer. Registration
has no units. Mints introduce units, and burns remove them. -/
namespace SoraSwap.FundingPorts
open Ledger (Asset State Op)
open FundingLedger (change)
open FundingUnits (Place valid credit debit)
open FundingJournal (Flow Journal)

abbrev Port (n : Nat) := Fin n × Place

variable {n : Nat} {s t : State n} {a : Asset} {xs : List (Op n)}
    {x y z w : Port n} {i j : Fin n} {k h b : Nat}

def Inlet (s : State n) (xs : List (Op n)) (a : Asset) (x : Port n) :=
  valid (credit (change (.balance a x.1))) xs (s.balance a x.1) x.2

def Outlet (t : State n) (xs : List (Op n)) (a : Asset) (y : Port n) :=
  valid (debit (change (.balance a y.1))) xs (t.balance a y.1) y.2

def Start (s : State n) (xs : List (Op n)) (a : Asset) (x : Port n) :=
  match x.2 with
  | .boundary k => k < s.balance a x.1
  | .row b k => ∃ q : Nat, xs[b]? = some (⟨a,.mint x.1 q⟩ : Op n) ∧ k < q

def Finish (t : State n) (xs : List (Op n)) (a : Asset) (y : Port n) :=
  match y.2 with
  | .boundary k => k < t.balance a y.1
  | .row b k => ∃ q : Nat, xs[b]? = some (⟨a,.burn y.1 q⟩ : Op n) ∧ k < q

inductive Cross (xs : List (Op n)) (a : Asset) : Port n → Port n → Prop
  | move {b k q : Nat} {i j : Fin n}
      (atRow : xs[b]? = some ⟨a,.transfer i j q⟩) (inside : k < q) :
      Cross xs a (i,.row b k) (j,.row b k)

theorem Cross.unique (one : Cross xs a x y) (two : Cross xs a x z) : y = z := by
  cases one with
  | move row _ =>
    cases two with
    | move other _ =>
      cases Option.some.inj (row.symm.trans other)
      rfl

theorem Cross.prior (one : Cross xs a y x) (two : Cross xs a z x) : y = z := by
  cases one with
  | move row _ =>
    cases two with
    | move other _ =>
      cases Option.some.inj (row.symm.trans other)
      rfl

theorem Cross.notStart (ok : Cross xs a y x) : ¬ Start s xs a x := by
  cases ok with
  | move row _ =>
    rintro ⟨_,other,_⟩
    cases Option.some.inj (row.symm.trans other)

theorem Cross.notFinish (ok : Cross xs a y x) : ¬ Finish t xs a y := by
  cases ok with
  | move row _ =>
    rintro ⟨_,other,_⟩
    cases Option.some.inj (row.symm.trans other)

theorem Start.inlet (ok : Start s xs a x) : Inlet s xs a x := by
  obtain ⟨i,p⟩ := x
  cases p
  · exact ok
  · obtain ⟨q,row,bound⟩ := ok
    exact ⟨_,row,by simpa [credit,change,Ledger.credit] using bound⟩

theorem Finish.outlet (ok : Finish t xs a x) : Outlet t xs a x := by
  obtain ⟨i,p⟩ := x
  cases p
  · exact ok
  · obtain ⟨q,row,bound⟩ := ok
    exact ⟨_,row,by simpa [debit,change,Ledger.debit] using bound⟩

theorem Cross.valid (h : Cross xs a y x) : Outlet t xs a y ∧ Inlet s xs a x := by
  cases h with
  | move row bound =>
    exact ⟨⟨_,row,by simpa [debit,change,Ledger.debit] using bound⟩,
      ⟨_,row,by simpa [credit,change,Ledger.credit] using bound⟩⟩

theorem inlet (ok : Inlet s xs a x) : Start s xs a x ∨ ∃ y, Cross xs a y x := by
  obtain ⟨i,p⟩ := x
  cases p with
  | boundary => exact .inl ok
  | row b k =>
    obtain ⟨⟨asset,action⟩,hit,good⟩ := ok
    by_cases same : a = asset
    · subst asset
      cases action <;> simp [change,credit,Ledger.credit] at good
      case transfer u v q =>
        split at good <;> try omega
        rename_i eq
        subst v
        exact .inr ⟨_,.move hit good⟩
      case mint v q =>
        split at good <;> try omega
        rename_i eq
        subst v
        exact .inl ⟨_,hit,good⟩
    · simp [credit,change,same,FundingPlan.empty] at good

theorem outlet (ok : Outlet t xs a y) : Finish t xs a y ∨ ∃ x, Cross xs a y x := by
  obtain ⟨i,p⟩ := y
  cases p with
  | boundary => exact .inl ok
  | row b k =>
    obtain ⟨⟨asset,action⟩,hit,good⟩ := ok
    by_cases same : a = asset
    · subst asset
      cases action <;> simp [change,debit,Ledger.debit] at good
      case transfer u v q =>
        split at good <;> try omega
        rename_i eq
        subst u
        exact .inr ⟨_,.move hit good⟩
      case burn u q =>
        split at good <;> try omega
        rename_i eq
        subst u
        exact .inl ⟨_,hit,good⟩
    · simp [debit,change,same,FundingPlan.empty] at good

inductive Local (s t : State n) (xs : List (Op n)) (a : Asset) : Port n → Port n → Prop
  | pair {i : Fin n} {u v : Place} (edge : Flow s t xs (.balance a i) u v) :
      Local s t xs a (i,u) (i,v)

theorem Local.unique (one : Local s t xs a x y) (two : Local s t xs a x z) : y = z := by
  cases one with
  | pair edge =>
    cases two with
    | pair other => rw [FundingUnits.noReuse edge other]

theorem Local.prior (one : Local s t xs a y x) (two : Local s t xs a z x) : y = z := by
  cases one with
  | pair edge =>
    cases two with
    | pair other => rw [FundingUnits.unambiguous edge other]

theorem Local.valid (ok : Local s t xs a x y) : Inlet s xs a x ∧ Outlet t xs a y := by
  cases ok with
  | pair edge =>
    obtain ⟨first,last,_⟩ := FundingUnits.allocation.mp edge
    exact ⟨first,last⟩

theorem forward (hist : Journal s t xs) (entry : Inlet s xs a x) : ∃ y, Local s t xs a x y := by
  obtain ⟨i,p⟩ := x
  obtain ⟨y,pay⟩ := FundingJournal.destination (c := .balance a i) (x := p) hist entry
  exact ⟨_,.pair pay⟩

theorem backward (hist : Journal s t xs) (out : Outlet t xs a y) : ∃ x, Local s t xs a x y := by
  obtain ⟨i,p⟩ := y
  obtain ⟨x,pay⟩ := FundingJournal.origin (c := .balance a i) (y := p) hist out
  exact ⟨_,.pair pay⟩

def time (boundary : Nat) (p : Port n) :=
  match p.2 with
  | .boundary _ => boundary
  | .row b _ => b+1

theorem Local.advances (hist : Journal s t xs) (ok : Local s t xs a x y) :
    time 0 x < time (xs.length+1) y := by
  cases ok with
  | @pair i u v edge =>
    cases u with
    | boundary k => cases v <;> simp [time]
    | row b k =>
      cases v with
      | boundary h =>
        obtain ⟨op,hit,_⟩ := (FundingUnits.allocation.mp edge).1
        exact Nat.succ_lt_succ (List.getElem?_eq_some_iff.mp hit).choose
      | row j h => exact Nat.succ_lt_succ (FundingJournal.earlier hist edge)

theorem Cross.same (h : Cross xs a y x) : time (xs.length+1) y = time 0 x := by
  cases h; rfl

theorem Outlet.bound (h : Outlet t xs a y) : time (xs.length+1) y ≤ xs.length+1 := by
  obtain ⟨i,p⟩ := y
  cases p with
  | boundary => exact Nat.le_refl _
  | row b k =>
    obtain ⟨_,row,_⟩ := h
    have small := (List.getElem?_eq_some_iff.mp row).choose
    exact Nat.le_succ_of_le small

end SoraSwap.FundingPorts
