/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsPosted
import SoraSwap.PostedExamples

/-!
A synthetic shout round. Funding and purchase use one interval. An
authenticated mark starts another. A rejected payment can be retried,
but a second successful debit would no longer match the option book.
-/
namespace SoraSwap.OptionsPostedExamples
open AssetPermitExamples (approve instantiate)
open PostedExamples (Item call selected allow)
open OptionsPosted (Manager Round State Feed Route Ready step write)
open OptionsCustody.Projection (applyCall)
open OptionsExercise.Projection (Context Packet Row publish)
open MultiSigner (Step)
open PostedHistory (batch posted scan lookup)
open SignerTimeline (Population)

set_option exponentiation.threshold 512
set_option maxRecDepth 8192

def unit := 10 ^ 28

def base : Manager 3 1 1 where
  address := "options.factory"
  config := ⟨1,0,10⟩
  scale := 0
  series := fun id => if id = 7 then some 0 else none
  seriesId := fun _ => 7
  seriesInverse := by
    intro id _ found
    split at found
    · exact (by assumption : id = 7).symm
    · contradiction
  position := fun id => if id = 1 then some 0 else none
  positionId := fun _ => 1
  positionInverse := by
    intro id _ found
    split at found
    · exact (by assumption : id = 1).symm
    · contradiction
  opening := 1
  now := fun _ => 2
  admin := fun _ => true
  assetOps := fun _ => true
  withdrawalOnly := false
  safeMode := false
  backlog := 0
  cap := 2
  oracle := 2
  stale := 2
  feed := fun _ => none

def origin : Ledger.State 3 :=
  ⟨fun a => if a = 10 then .closed else .absent,
   fun a => if a = 10 then 24 * unit else 0,
   fun a i => if a = 10 ∧ i = 0 then 24 * unit else 0⟩

theorem backed : Ledger.Backed origin := by
  intro a
  by_cases hit : a = 10
  · subst a; decide +kernel
  · simp [origin,hit]; rfl

def round : Round :=
  ⟨⟨1,1,10,8 * unit,2500,10000,unit,⟨5000,3000,9500,1000⟩,false⟩,10000,-1,-1,none⟩

def opened : State 3 1 1 :=
  ⟨OptionsCustody.Projection.empty origin 1 1,1,1,fun _ => round⟩

def fund : Item :=
  ⟨approve "options.factory" "fund_series_collateral" Route.fund.signature.params
    [("series_id","7"),("amount","10")]
    [.transfer (.fixed 10) .authority (.fixed 1) (.param "amount")],
   [⟨10,.transfer 0 1 (10 * unit)⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def buy : Item :=
  ⟨approve "options.factory" "buy_shout" Route.buyShout.signature.params
    [("series_id","7"),("notional","4")]
    [.transfer (.fixed 10) .authority (.fixed 1) (.quoted unit)],
   [⟨10,.transfer 0 1 unit⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def exercise : Item :=
  ⟨approve "options.factory" "exercise_shout_position" Route.shout.signature.params
    [("position_id","1")]
    [.transfer (.fixed 10) (.fixed 1) .authority (.quoted (2 * unit))],
   [⟨10,.transfer 1 0 (2 * unit)⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def policy := PostedExamples.policy [fund,buy,exercise]
def deposit := call fund
def purchase := call buy
def pay := call exercise

theorem picked :
    lookup policy (batch deposit) = some fund.approval ∧
    lookup policy (batch purchase) = some buy.approval ∧
    lookup policy (batch pay) = some exercise.approval := by
  have distinct : (policy.approvals.map PostedExamples.method).Nodup := by decide +kernel
  exact ⟨selected distinct (.head _),selected distinct (.tail _ (.head _)),
    selected distinct (.tail _ (.tail _ (.head _)))⟩

def funded := write opened 2 (applyCall base.config allow opened.cash 0 (.fund 0 (10 * unit)))
  (.fund 0 (10 * unit))

def bought := write funded 2
  (applyCall base.config allow funded.cash 0 (.buy 0 0 (4 * unit) unit (4 * unit)))
  (.buy 0 1 (4 * unit))

theorem issued :
    step policy base opened (batch deposit) = some funded ∧
    step policy base funded (batch purchase) = some bought ∧
    step policy {base with safeMode := true} funded (batch purchase) = none ∧
    step policy base bought (batch pay) = none := by
  simp only [step,picked.1,picked.2.1,picked.2.2,Option.bind_eq_bind,Option.bind_some]
  refine ⟨?_,rfl,rfl,rfl⟩
  have label : OptionsPosted.route (batch deposit).name = some .fund := OptionsPosted.named .fund
  have arg : OptionsPosted.read base policy.resolve fund.approval.ticket .fund =
      some (.fund 0 (10 * unit)) := rfl
  have who : policy.resolve.account (policy.users fund.approval.ticket.key).account = some 0 := rfl
  rw [label,Option.bind_some,who,Option.bind_some,arg,Option.bind_some]
  rfl

def purchases (p : Population) : List (Step p 3) := [.invoke deposit,.invoke purchase]

theorem purchased (p : Population) :
    OptionsPosted.Checked policy base opened (purchases p) bought := by
  apply OptionsPosted.verified ⟨OptionsCustody.started base.config 1 1 backed,by decide +kernel⟩
  have yes : posted opened.ledger (purchases p) = [batch deposit,batch purchase] := rfl
  simp only [yes,scan,issued.1,issued.2.1,Option.bind_some]

def oracle : Context 3 := ⟨2,2,true,false,3,2⟩
def mark : Packet := ⟨3,1,.mark 15000⟩
def row : Row := ⟨1,-1,none,some mark,15000⟩
def feed : Feed 3 :=
  ⟨round.terms,-1,3,[(oracle,mark)],row,.update (.initial 3)
    (show publish round.terms oracle (OptionsExercise.Projection.start (-1)) mark = some row from rfl)⟩

def manager := {base with feed := fun _ => some feed, opening := 3, now := fun _ => 4}
def start := {bought with slot := 3}
def paid := write start 4 (applyCall base.config allow start.cash 0 (.close 0 (2 * unit)))
  (.exercise 0 .shout)

theorem ready : Ready manager start := by
  have first : OptionsCustody.Projection.execute base.config allow opened.cash 0
      (.fund 0 (10 * unit)) = some funded.cash := rfl
  have second : OptionsCustody.Projection.execute base.config allow funded.cash 0
      (.buy 0 0 (4 * unit) unit (4 * unit)) = some bought.cash := rfl
  exact ⟨(OptionsCustody.preserves (OptionsCustody.preserves
    (OptionsCustody.started base.config 1 1 backed) first).1 second).1,Nat.le_refl 3⟩

theorem settlement :
    step policy manager start (batch pay) = some paid ∧
    step policy manager paid (batch pay) = none ∧
    step policy {manager with assetOps := fun _ => false} start (batch pay) = none ∧
    step policy {manager with now := fun _ => 6} start (batch pay) = none ∧
    step policy {manager with now := fun _ => 2} start (batch pay) = none ∧
    step policy {manager with feed := fun _ => none} start (batch pay) = none := by
  simp only [step,picked.2.2,Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def denied := call exercise (fun _ _ => false)
def history (p : Population) : List (Step p 3) := [.invoke pay]
def retry (p : Population) : List (Step p 3) := .invoke denied :: history p

theorem rollback (p : Population) :
    Ledger.run denied.inv.auth start.ledger denied.inv.ops = none ∧
    Ledger.commit denied.inv.auth start.ledger denied.inv.ops = start.ledger ∧
    posted start.ledger (retry p) = posted start.ledger (history p) := ⟨rfl,rfl,rfl⟩

theorem replay (p : Population) :
    scan (step policy manager) start (posted start.ledger (history p)) = some paid ∧
    MultiSigner.ledger start.ledger (history p) = paid.ledger := by
  refine ⟨?_,rfl⟩
  have one : posted start.ledger (history p) = [batch pay] := rfl
  simp only [one,scan,settlement.1,Option.bind_some]

theorem checked (p : Population) : OptionsPosted.Checked policy manager start (history p) paid :=
  OptionsPosted.verified ready (replay p).1

theorem retried (p : Population) : OptionsPosted.Checked policy manager start (retry p) paid :=
  OptionsPosted.verified ready (by rw [(rollback p).2.2]; exact (replay p).1)

theorem balances :
    (bought.rounds 0).series.active = true ∧ bought.next = 2 ∧
    bought.cash.book.reserved = 4 * unit ∧ bought.cash.book.free = 7 * unit ∧
    paid.cash.book.reserved = 0 ∧ paid.cash.book.free = 9 * unit ∧
    paid.cash.book.settled = 2 * unit ∧ (paid.rounds 0).series.active = false ∧
    paid.ledger.balance 10 0 = 15 * unit ∧ paid.ledger.balance 10 1 = 9 * unit :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem duplicate (p : Population) :
    (Ledger.run allow paid.ledger pay.inv.ops).isSome = true ∧
    scan (step policy manager) start
      (posted start.ledger (history p ++ [.invoke pay])) = none := by
  refine ⟨rfl,?_⟩
  rw [PostedHistory.append,(replay p).2,PostedHistory.scan_append,(replay p).1]
  have last : posted paid.ledger ([.invoke pay] : List (Step p 3)) = [batch pay] := rfl
  rw [last]
  simp only [Option.bind_some,scan,settlement.2.1,Option.bind_none]

end SoraSwap.OptionsPostedExamples
