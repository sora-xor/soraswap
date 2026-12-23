/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FundingPassage

/-! Per-position principal and supply consequences. The supply account
is a separate allocation, with one increase per mint and one decrease
per burn. It does not assign owners to fungible supply. -/
namespace SoraSwap.FundingReport
open Ledger (Asset State Op)
open FundingPorts (Port Start Finish)
open FundingUnits (Place Assigned valid debit credit)
open FundingJournal (Journal Flow)
open FundingLedger (Cell change amount)
open FundingRoute (Journey root route)
open FundingPassage (Through inspect)

variable {n : Nat} {s t : State n} {xs : List (Op n)} {c : Cell n}
    {x y : Place} {a : Asset} {i j k : Nat} {o : Op n}

def Income (s : State n) (xs : List (Op n)) (c : Cell n) (x : Place) :=
  valid (credit (change c)) xs (amount s c) x

def Use (t : State n) (xs : List (Op n)) (c : Cell n) (y : Place) :=
  valid (debit (change c)) xs (amount t c) y

structure Allocation (s t : State n) (xs : List (Op n)) (c : Cell n) : Prop where
  allPaid : ∀ y, Use t xs c y → ∃ x, Flow s t xs c x y ∧
    ∀ other, Flow s t xs c other y → x = other
  allUsed : ∀ x, Income s xs c x → ∃ y, Flow s t xs c x y ∧
    ∀ other, Flow s t xs c x other → y = other
  earlier : ∀ j h i k, Flow s t xs c (.row j h) (.row i k) → j < i
  decision : ∀ x i k, FundingCausality.draw (change c) (amount s c) xs i k = some x ↔
    Flow s t xs c x (.row i k)

theorem allocate (hist : Journal s t xs) (c : Cell n) : Allocation s t xs c := by
  refine ⟨?_,?_,fun _ _ _ _ => FundingJournal.earlier hist,
    fun _ _ _ => FundingCausality.exact (hist.enough c)⟩
  · intro y good
    obtain ⟨x,edge⟩ := FundingJournal.origin hist good
    exact ⟨x,edge,fun _ => FundingUnits.unambiguous edge⟩
  · intro x good
    obtain ⟨y,edge⟩ := FundingJournal.destination hist good
    exact ⟨y,edge,fun _ => FundingUnits.noReuse edge⟩

def Effect (s t : State n) (xs : List (Op n)) (i : Nat) (o : Op n) : Prop :=
  match o.action with
  | .registerOnce => ∀ c, change c o = FundingPlan.empty
  | .mint dst q => ∀ k < q,
      (∃ y, Journey s t xs o.asset (dst,.row i k) y) ∧
      ∃ use, Flow s t xs (.supply o.asset) (.row i k) use
  | .burn src q => ∀ k < q,
      (∃ x, Journey s t xs o.asset x (src,.row i k)) ∧
      ∃ origin, Flow s t xs (.supply o.asset) origin (.row i k)
  | .transfer src dst q => ∀ k < q,
      let u : Port n := (src,.row i k)
      let v : Port n := (dst,.row i k)
      ∃ x y, Through s t xs o.asset u v x y ∧ inspect s t xs o.asset u v = some (x,y) ∧
        route s t xs o.asset x = some y ∧ root s t xs o.asset y = some x

theorem effect (hist : Journal s t xs) (pos : xs[i]? = some o) : Effect s t xs i o := by
  obtain ⟨asset,act⟩ := o
  cases act with
  | registerOnce =>
    intro c
    cases c <;> simp [change,Ledger.debit,Ledger.credit,Ledger.destroyed,Ledger.issued,
      FundingPlan.empty]
  | mint dst q =>
    intro k small
    refine ⟨FundingRoute.traversed hist ⟨q,pos,small⟩,FundingJournal.destination hist ?_⟩
    exact ⟨_,pos,by simpa [credit,change,Ledger.issued] using small⟩
  | burn src q =>
    intro k small
    refine ⟨FundingRoute.traced hist ⟨q,pos,small⟩,FundingJournal.origin hist ?_⟩
    exact ⟨_,pos,by simpa [debit,change,Ledger.destroyed] using small⟩
  | transfer src dst q =>
    intro k small
    exact FundingPassage.transfer hist pos small

structure Report (s t : State n) (xs : List (Op n)) : Prop where
  journal : Journal s t xs
  cells : ∀ c, Allocation s t xs c
  each : ∀ i o, xs[i]? = some o → Effect s t xs i o
  inverse : ∀ a x y, (route s t xs a x = some y ↔ root s t xs a y = some x) ∧
    ((∃ z, route s t xs a x = some z) ↔ Start s xs a x) ∧
    ((∃ z, root s t xs a y = some z) ↔ Finish t xs a y)

theorem report (hist : Journal s t xs) : Report s t xs :=
  ⟨hist,allocate hist,fun _ _ => effect hist,fun _ _ _ => FundingPassage.bijective hist⟩

end SoraSwap.FundingReport
