/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmViews

/-!
Exact disclosure for adaptive sequences of read-only calls on a fixed
snapshot. The caller observes query names, typed returns and abort codes.
Host logs, gas, timing and changes between calls are outside this relation.
The read scope describes the caller's choices. The five views are public.
-/
namespace SoraSwap.CodeFarmRead
open CodeFarmViews (Query Answer Stored position input read answer returned)
open FarmCalls (Snapshot)
open FarmCustody (Venue)
open CodePolicy (Loaded)
open FarmArithmetic (carryShare)

variable {n : Nat} {x y : Loaded} {s t : Snapshot n} {v w : Venue n}
  {a b : Stored}

def Same (v : Venue n) (s : Snapshot n) (w : Venue n) (t : Snapshot n) : Query → Prop
  | .main => True
  | .config =>
    v.principal = w.principal ∧ v.reward = w.reward ∧ v.treasury = w.treasury ∧ v.rate = w.rate
  | .state =>
    s.farm.slot = t.farm.slot ∧ s.farm.index.value = t.farm.index.value ∧
    carryShare s.farm.index s.totals.stake = carryShare t.farm.index t.totals.stake
  | .mirror key =>
    (position s key).map (fun p => (p.stake,p.accrued,p.claimed)) =
      (position t key).map (fun p => (p.stake,p.accrued,p.claimed)) ∧
    s.totals.stake = t.totals.stake ∧ s.farm.budget = t.farm.budget ∧
      s.totals.distributed = t.totals.distributed ∧ v.rate = w.rate
  | .debt key =>
    (position s key).map (fun p => (p.debt,p.carryDebt)) =
      (position t key).map (fun p => (p.debt,p.carryDebt))

theorem disclosure (q : Query) : answer v s q = answer w t q ↔ Same v s w t q := by
  cases q with
  | main | config | state => simp [Same,answer]
  | mirror key | debt key =>
    cases first : position s key <;> cases second : position t key <;>
      simp [Same,answer,first,second,and_assoc]

theorem exactView (left : CodeFarmImage.Checked x) (right : CodeFarmImage.Checked y) (q : Query) :
    read x.file v s a q = read y.file w t b q ↔ Same v s w t q := by
  rw [returned left,returned right,Option.some.injEq,disclosure]

/-- The views have no access to ledger accounts, contributions by payer,
the payment journal or the explicit presence of a zero carry debt. -/
theorem privateData (ok : CodeFarmImage.Checked x) (v : Venue n) (s : Snapshot n)
    (a b : Stored) (ledger : Ledger.State n) (funds : FarmCustody.Funds n)
    (payments : List (FarmJournal.Payment n)) (q : Query) :
    read x.file v s a q =
      read x.file v {s with ledger,funds,payments} b q := by
  rw [returned ok,returned ok]
  cases q <;> rfl

/-- The return value alone hides this storage choice. The symbolic
execution transcript can distinguish it. -/
theorem storage {key : String} {p : Staking.Farm.Position} (ok : CodeFarmImage.Checked x)
    (hit : position s key = some p) (zero : p.carryDebt = 0)
    (present : a key = true) (absent : b key = false) :
    CodeFarmGuards.inspect x.file (input s a (.debt key)) ≠
      CodeFarmGuards.inspect x.file (input s b (.debt key)) ∧
    read x.file v s a (.debt key) = read x.file v s b (.debt key) := by
  rw [CodeFarmGuards.actual ok,CodeFarmGuards.actual ok,returned ok,returned ok]
  simp only [input,CodeFarmViews.selected,hit,present,absent,Query.action,
    CodeFarmSelect.select,CodeFarmSelect.Input.carry,Option.map_some,Option.getD_some,zero]
  exact ⟨by decide +kernel,trivial⟩

inductive Plan (n : Nat) where
  | done
  | ask (q : Query) (next : Option (Answer n) → Plan n)

def collect (file : CodeImage.File) (v : Venue n) (s : Snapshot n) (a : Stored) :
    Plan n → List (Query × Option (Answer n))
  | .done => []
  | .ask q next =>
    let result := read file v s a q
    (q,result) :: collect file v s a (next result)

/-- Equality is necessary and sufficient only on the queries actually
made, including any replies that caused the caller to stop. -/
theorem adaptive (left : CodeFarmImage.Checked x) (right : CodeFarmImage.Checked y) (plan : Plan n) :
    collect x.file v s a plan = collect y.file w t b plan ↔
      ∀ q ∈ (collect x.file v s a plan).map Prod.fst, Same v s w t q := by
  induction plan with
  | done => simp [collect]
  | ask q next ih =>
    simp only [collect,List.cons.injEq,Prod.mk.injEq,true_and,List.map_cons,List.forall_mem_cons]
    constructor
    · rintro ⟨same,tail⟩
      rw [← same] at tail
      exact ⟨(exactView left right q).mp same,(ih _).mp tail⟩
    · rintro ⟨same,tail⟩
      have eq := (exactView (v := v) (s := s) (w := w) (t := t)
        (a := a) (b := b) left right q).mpr same
      rw [← eq]
      exact ⟨rfl,(ih _).mpr tail⟩

def Within (scope : Query → Prop) : Plan n → Prop
  | .done => True
  | .ask q next => scope q ∧ ∀ reply, Within scope (next reply)

theorem visible {scope : Query → Prop} {plan : Plan n} (allowed : Within scope plan)
    (file : CodeImage.File) (v : Venue n) (s : Snapshot n) (a : Stored) :
    ∀ q ∈ (collect file v s a plan).map Prod.fst, scope q := by
  induction plan with
  | done => simp [collect]
  | ask q next ih =>
    rw [collect,List.map_cons,List.forall_mem_cons]
    exact ⟨allowed.1,ih _ (allowed.2 _)⟩

theorem byScope (left : CodeFarmImage.Checked x) (right : CodeFarmImage.Checked y)
    (scope : Query → Prop) :
    (∀ plan : Plan n, Within scope plan → collect x.file v s a plan = collect y.file w t b plan) ↔
      ∀ q, scope q → Same v s w t q := by
  constructor
  · intro same q allowed
    have eq := same (.ask q fun _ => .done) ⟨allowed,fun _ => trivial⟩
    exact (adaptive left right _).mp eq q (by simp [collect])
  · intro same plan allowed
    apply (adaptive left right plan).mpr
    exact fun q hit => same q (visible allowed _ _ _ _ q hit)

/-- Compare two stores without implying that ownership may be changed
by a transaction. The projection keeps names, order and all amounts. -/
def owners (f : String → Fin n → Fin n) (ps : FarmCalls.Store n) : FarmCalls.Store n :=
  ps.map fun (k,who,p) => (k,f k who,p)

theorem lookup (f : String → Fin n → Fin n) (s : Snapshot n) (k : String) :
    position {s with positions := owners f s.positions} k = position s k := by
  simp only [position]
  induction s.positions with
  | nil => rfl
  | cons row ps ih =>
    obtain ⟨name,who,p⟩ := row
    by_cases eq : k = name
    · simp [owners,FarmCalls.find,eq]
    · simp [owners,FarmCalls.find,eq,Option.map_map,Function.comp_def] at ih ⊢
      exact ih

theorem hidden (ok : CodeFarmImage.Checked x) (v : Venue n) (s : Snapshot n)
    (a b : Stored) (f : String → Fin n → Fin n) (ledger : Ledger.State n)
    (funds : FarmCustody.Funds n) (payments : List (FarmJournal.Payment n)) (plan : Plan n) :
    collect x.file v s a plan =
      collect x.file v {s with ledger,funds,payments,positions := owners f s.positions} b plan := by
  apply (adaptive ok ok plan).mpr
  intro q _
  apply (disclosure _).mp
  change answer v s q = answer v {s with positions := owners f s.positions} q
  cases q <;> simp [answer,lookup]

end SoraSwap.CodeFarmRead
