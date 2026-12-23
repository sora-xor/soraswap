/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsPostedExamples
import SoraSwap.OptionsEmpty
import SoraSwap.NoticeTrace

/-!
The synthetic funded shout position from OptionsPostedExamples exercises
at the strike. A committed call releases collateral without paying the
buyer. The host's outcome is needed to distinguish it from a failed try.
-/
namespace SoraSwap.OptionsZeroExamples
open OptionsPostedExamples (base unit origin backed opened funded bought start round oracle)
open AssetPermitExamples (approve instantiate)
open PostedExamples (Item call selected allow)
open OptionsPosted (Feed Route write)
open OptionsCustody.Projection (execute applyCall)
open OptionsExercise.Projection (Packet Row publish)
open PostedHistory (batch lookup posted scan)
open OptionsEmpty (step)
open SignerTimeline (Population)
open NoticeTrace (Entry steps consistent notices)

set_option exponentiation.threshold 512
set_option maxRecDepth 8192

def item : Item :=
  ⟨approve "options.factory" "exercise_shout_position" Route.shout.signature.params
    [("position_id","1")] [],[],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def policy := PostedExamples.policy [item]
def exercise := call item
def mark : Packet := ⟨3,1,.mark 10_000⟩
def row : Row := ⟨1,-1,none,some mark,10_000⟩
def feed : Feed 3 :=
  ⟨round.terms,-1,3,[(oracle,mark)],row,.update (.initial 3)
    (show publish round.terms oracle (OptionsExercise.Projection.start (-1)) mark = some row from rfl)⟩
def manager := {OptionsPostedExamples.manager with feed := fun _ => some feed}
def closed := write start 4 (applyCall base.config allow start.cash 0 (.close 0 0))
  (.exercise 0 .shout)

theorem picked : lookup policy (batch exercise) = some item.approval := by
  have distinct : (policy.approvals.map PostedExamples.method).Nodup := by decide +kernel
  exact selected distinct (.head _)

theorem settlement :
    step policy manager start (batch exercise) = some closed ∧
    step policy manager closed (batch exercise) = none := by
  simp only [step,picked,Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl⟩

theorem applied :
    OptionsEmpty.Applied policy manager start exercise closed item.approval .shout 0
      (.exercise 0 .shout) := by
  obtain ⟨a,r,actor,i,app⟩ := OptionsEmpty.applied settlement.1
  have approval := Option.some.inj ((PostedHistory.lookup_iff.mpr app.approved).symm.trans picked)
  subst a
  have name : r.name = Route.shout.name := app.entry.symm
  have route : r = .shout := Option.some.inj (by rw [← OptionsPosted.named r,name,OptionsPosted.named])
  subst r
  have who := app.authority
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  rw [issued.valid.authority] at who
  have actorId : actor = 0 := Option.some.inj who.symm
  subst actor
  have action : i = .exercise 0 .shout := Option.some.inj app.decoded.symm
  subst i
  exact app

theorem balances :
    start.cash.book.reserved = 4 * unit ∧ start.cash.book.free = 7 * unit ∧
    closed.cash.book.reserved = 0 ∧ closed.cash.book.free = 11 * unit ∧
    closed.cash.book.settled = 0 ∧ closed.cash.book.premiums = unit ∧
    closed.cash.book.positions 0 = some ⟨0,0,4 * unit,0,unit,0,true⟩ ∧
    closed.ledger = start.ledger ∧ closed.ledger.balance 10 0 = 13 * unit ∧
    closed.ledger.balance 10 1 = 11 * unit ∧ closed.next = 2 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,applied.unchanged.2.1,rfl,rfl,rfl⟩

theorem lifetime :
    OptionsLifetime.Ready (fun _ => 0) manager.config start.cash start.next ∧
    OptionsLifetime.Ready (fun _ => 0) manager.config closed.cash closed.next := by
  have safe : LedgerScale.Safe (fun _ => 0) origin := by
    refine ⟨backed,fun _ => by decide,?_,?_,?_⟩
    · intro a
      change 10 ^ 28 ∣ if a = 10 then 24 * unit else 0
      split <;> decide +kernel
    · intro a i
      change 10 ^ 28 ∣ if a = 10 ∧ i = 0 then 24 * unit else 0
      split <;> decide +kernel
    · intro a
      change (if a = 10 then 24 * unit else 0) < 2 ^ 511 * 10 ^ 28
      split <;> decide +kernel
  have first : execute base.config allow opened.cash 0 (.fund 0 (10 * unit)) = some funded.cash := rfl
  have second : execute base.config allow funded.cash 0 (.buy 0 0 (4 * unit) unit (4 * unit)) =
      some bought.cash := rfl
  have initial := OptionsLifetime.start safe base.config 1 1 (by decide +kernel)
  have deposit : OptionsLifetime.History (fun _ => 0) base.config opened.cash 1 funded.cash 1 :=
    .accepted .start allow 0 (.fund 0 (10 * unit)) rfl
      (by unfold OptionsLifetime.Aligned; decide +kernel) first
  have purchase : OptionsLifetime.History (fun _ => 0) base.config opened.cash 1 bought.cash 2 :=
    .accepted deposit allow 0 (.buy 0 0 (4 * unit) unit (4 * unit)) ⟨by decide,by decide,rfl⟩
      (by unfold OptionsLifetime.Aligned; decide +kernel) second
  have prior : OptionsLifetime.Ready (fun _ => 0) manager.config start.cash start.next :=
    (OptionsLifetime.preserved initial purchase).1
  obtain ⟨_,sel,ok,_⟩ := applied.selected
  refine ⟨prior,?_⟩
  rw [applied.result]
  exact OptionsLifetime.write prior sel rfl trivial ok _

theorem no_repeat {z : OptionsCustody.Projection.Factory 3 1 1} {total : Nat}
    (later : OptionsCustody.History base.config closed.cash z total)
    (auth : Ledger.Admit 3) (actor : Fin 3) (desired : Nat) :
    execute base.config auth z actor (.close 0 desired) = none := by
  obtain ⟨_,sel,ok,_⟩ := applied.selected
  cases sel
  exact OptionsCustody.no_replay lifetime.1.scale.sound ok later actor auth desired

def attempt (p : Population) (done : Bool) : List (Entry p 3) := [.invoke exercise done]

theorem accepted (p : Population) :
    scan (step policy manager) start (notices (attempt p true)) = some closed := by
  change scan _ start [batch exercise] = _
  simp only [scan,settlement.1,Option.bind_some]

theorem outcomes (p : Population) :
    consistent start.ledger (attempt p true) = true ∧
    consistent start.ledger (attempt p false) = true ∧
    steps (attempt p true) = steps (attempt p false) ∧
    posted start.ledger (steps (attempt p true)) = [] ∧
    posted start.ledger (steps (attempt p false)) = [] ∧
    notices (attempt p true) = [batch exercise] ∧ notices (attempt p false) = [] ∧
    scan (step policy manager) start (notices (attempt p true)) = some closed ∧
    scan (step policy manager) start (notices (attempt p false)) = some start ∧
    closed ≠ start := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,accepted p,rfl,?_⟩
  intro same
  have eq := congrArg (fun s : OptionsPosted.State 3 1 1 => s.cash.book.reserved) same
  rw [balances.2.2.1,balances.1] at eq
  contradiction

theorem retry (p : Population) :
    scan (step policy manager) start (notices (attempt p false ++ attempt p true)) = some closed :=
  accepted p

/-- A second committed exercise invalidates the scan for every suffix,
    even when both empty entries are consistent with the ledger. -/
theorem replay (p : Population) (tail : List (Entry p 3)) :
    consistent start.ledger (attempt p true ++ attempt p true) = true ∧
    scan (step policy manager) start (notices (attempt p true ++ attempt p true ++ tail)) = none := by
  refine ⟨rfl,?_⟩
  change scan _ start (batch exercise :: batch exercise :: notices tail) = none
  simp only [scan,settlement.1,settlement.2,Option.bind_some,Option.bind_none]

/-- A zero quote cannot suppress a positive payment, and a paid
    approval cannot be routed through the empty handler. -/
theorem mismatched :
    step policy OptionsPostedExamples.manager start (batch exercise) = none ∧
    step OptionsPostedExamples.policy manager start (batch OptionsPostedExamples.pay) = none ∧
    OptionsPosted.step policy manager start (batch exercise) = none ∧
    step policy manager start {batch exercise with tag := none} = none := by
  refine ⟨?_,OptionsEmpty.nonempty (by intro eq; contradiction),?_,rfl⟩
  all_goals simp only [step,OptionsPosted.step,picked,Option.bind_eq_bind,Option.bind_some]; rfl

theorem controls :
    step policy {manager with assetOps := fun _ => false} start (batch exercise) = none ∧
    step policy {manager with now := fun _ => 2} start (batch exercise) = none ∧
    step policy {manager with now := fun _ => 6} start (batch exercise) = none ∧
    step policy {manager with address := "other.factory"} start (batch exercise) = none ∧
    step policy {manager with feed := fun _ => none} start (batch exercise) = none := by
  simp only [step,picked,Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Nonempty transfers constrain the host outcome in both directions. -/
theorem tamper (p : Population) :
    consistent start.ledger ([.invoke OptionsPostedExamples.pay false] : List (Entry p 3)) = false ∧
    consistent start.ledger ([.invoke OptionsPostedExamples.denied true] : List (Entry p 3)) = false := by
  exact ⟨rfl,rfl⟩

end SoraSwap.OptionsZeroExamples
