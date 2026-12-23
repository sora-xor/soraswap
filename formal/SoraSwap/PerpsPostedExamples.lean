/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PerpsPosted
import SoraSwap.PostedExamples

/-!
Synthetic signed orders. A position can close at its entry mark, or a
later oracle interval can start with the same position already queued.
In the latter case the keeper is also the trader. Only a manual pass pays
a keeper. A separate receipt belongs to somebody other than the caller.
-/
namespace SoraSwap.PerpsPostedExamples
open PerpsPosted (Manager State Book Row Route step Ready introduced finished closeQuote scanned)
open AssetPermitExamples (approve instantiate)
open PostedExamples (Item call selected allow)
open PostedHistory (posted batch scan lookup)
open MultiSigner (Step)
open SignerTimeline (Population)

set_option exponentiation.threshold 512
set_option maxRecDepth 8192

def unit := 10 ^ 28
def manager : Manager 3 where
  address := "perps.perps_engine"
  asset := 10
  vault := 1
  owner := 0
  runner := 2
  market := 1
  nextMarket := 2
  keys := [1]
  otherMargin := 0
  otherFunding := 0
  otherOwed := 0
  now := fun _ => 1
  assetOps := fun _ => true
  mark := 10000
  reference := 10000
  attestation := 7
  oracleSlot := 1
  stale := 5
  current := ⟨20000,4000,2000,10,1⟩
  changes := ⟨20000,4000,1000,10,1⟩
  due := 0
  active := true
  guarded := false
  withdrawalOnly := false
  safeMode := false
  cap := 100
  clamp := 10000
  backlog := 0
  backlogCap := 0
  backlogLimit := 0
  stressLimit := 0
  enabled := true
  cadence := 2
  limit := 1

def origin : Ledger.State 3 :=
  ⟨fun a => if a = 10 then .closed else .absent,
   fun a => if a = 10 then 40 * unit else 0,
   fun a k => if a = 10 then (if k = 0 then 30 * unit else if k = 1 then 10 * unit else 0) else 0⟩

theorem backed : Ledger.Backed origin := by
  intro a
  by_cases hit : a = 10
  · subst a; decide +kernel
  · simp [origin,hit]; rfl

def blank : Row 3 := ⟨0,0,0,⟨0,0,0,0,0⟩⟩
def start : State 3 :=
  ⟨origin,1,⟨⟨⟨10,0,0,0⟩,0,0,0⟩,ActivePositions.Projection.empty,fun _ => blank,1,0,1,1,1⟩⟩

theorem ready : Ready manager start :=
  ⟨backed,ActivePositions.init,by decide +kernel,rfl⟩

def enter : Item :=
  ⟨approve "perps.perps_engine" "open_position" Route.enter.signature.params
    [("market_id","1"),("size","10"),("margin","6"),("requested_leverage_bps","0")]
    [.transfer (.fixed 10) .authority (.fixed 1) (.quoted (6 * unit))],
   [⟨10,.transfer 0 1 (6 * unit)⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def close : Item :=
  ⟨approve "perps.perps_engine" "close_position" Route.close.signature.params
    [("position_id","1")]
    [.transfer (.fixed 10) (.fixed 1) .authority (.quoted (6 * unit))],
   [⟨10,.transfer 1 0 (6 * unit)⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def pass : Item :=
  ⟨approve "perps.perps_engine" "run_liquidation_pass" Route.liquidate.signature.params
    [("market_id","1"),("max_positions","1")]
    [.transfer (.fixed 10) (.fixed 1) .authority (.quoted unit),
     .transfer (.fixed 10) (.fixed 1) .authority (.quoted unit)],
   [⟨10,.transfer 1 0 unit⟩,⟨10,.transfer 1 0 unit⟩],
   ⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def tick : Item :=
  ⟨approve "perps.perps_engine" "native_lifecycle_tick" Route.tick.signature.params []
    [.transfer (.fixed 10) (.fixed 1) .authority (.quoted (2 * unit))],
   [⟨10,.transfer 1 0 (2 * unit)⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def claim : Item :=
  ⟨approve "perps.perps_engine" "claim_funding_owed" Route.claim.signature.params [("position_id","1")]
    [.transfer (.fixed 10) (.fixed 1) (.fixed 2) (.quoted (3 * unit))],
   [⟨10,.transfer 1 2 (3 * unit)⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def policy := PostedExamples.policy [enter,close,pass,tick,claim]
def openCall := call enter
def pay := call close
def manual := call pass
def native := call tick
def collect := call claim

theorem picked :
    lookup policy (batch openCall) = some enter.approval ∧
    lookup policy (batch pay) = some close.approval ∧
    lookup policy (batch manual) = some pass.approval ∧
    lookup policy (batch native) = some tick.approval ∧
    lookup policy (batch collect) = some claim.approval := by
  have distinct : (policy.approvals.map PostedExamples.method).Nodup := by decide +kernel
  exact ⟨selected distinct (.head _),selected distinct (.tail _ (.head _)),
    selected distinct (.tail _ (.tail _ (.head _))),
    selected distinct (.tail _ (.tail _ (.tail _ (.head _)))),
    selected distinct (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩

def table := (ActivePositions.Projection.append start.book.table 1).getD start.book.table
def held : State 3 :=
  ⟨Ledger.commit allow origin openCall.inv.ops,1,
    introduced start.book 0 ⟨16,6,0,0⟩ ⟨10,10000,0,6,0⟩ table⟩
def paid : State 3 :=
  ⟨Ledger.commit allow held.ledger pay.inv.ops,1,
    finished held.book 1 (closeQuote held.book (held.book.rows 1).position 10000)⟩

theorem steps :
    step policy manager start (batch openCall) = some held ∧
    step policy manager held (batch pay) = some paid ∧
    step policy manager paid (batch pay) = none ∧
    step policy {manager with safeMode := true} start (batch openCall) = none ∧
    step policy {manager with cap := 9} start (batch openCall) = none ∧
    step policy {manager with now := fun _ => 8} held (batch pay) = none := by
  simp only [step,picked.1,picked.2.1,Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def history (p : Population) : List (Step p 3) := [.invoke openCall,.invoke pay]

theorem replay (p : Population) :
    scan (step policy manager) start (posted start.ledger (history p)) = some paid ∧
    MultiSigner.ledger start.ledger (history p) = paid.ledger := by
  have two : posted start.ledger (history p) = [batch openCall,batch pay] := rfl
  refine ⟨?_,rfl⟩
  simp only [two,scan,steps.1,steps.2.1,Option.bind_some]

theorem checked (p : Population) : PerpsPosted.Checked policy manager start (history p) paid :=
  PerpsPosted.verified ready (replay p).1

theorem duplicate (p : Population) :
    (Ledger.run allow paid.ledger pay.inv.ops).isSome = true ∧
    scan (step policy manager) start
      (posted start.ledger (history p ++ [.invoke pay])) = none := by
  refine ⟨rfl,?_⟩
  rw [PostedHistory.append,(replay p).2,PostedHistory.scan_append,(replay p).1]
  have last : posted paid.ledger ([.invoke pay] : List (Step p 3)) = [batch pay] := rfl
  rw [last]
  simp only [Option.bind_some,scan,steps.2.2.1,Option.bind_none]

def later := {manager with mark := 6000,reference := 6000,now := fun _ => 3}
def waiting : State 3 :=
  ⟨held.ledger,2,held.book.put 1 {(held.book.rows 1) with status := 3,queued := 2}⟩

theorem waiting_ready : Ready later waiting :=
  ⟨Ledger.batch_preserves allow openCall.inv.ops backed,
    (ActivePositions.added (id := 1) ActivePositions.init (by decide) (fun h => h rfl)
      (show ActivePositions.Projection.append ActivePositions.Projection.empty 1 = some table from rfl)).1,
    by decide +kernel,rfl⟩

def settled (isNative : Bool) : State 3 :=
  let out := scanned later waiting.book 0 3 1 isNative
  ⟨Ledger.commit allow waiting.ledger out.2,3,out.1⟩

theorem scans :
    step policy later waiting (batch manual) = some (settled false) ∧
    step policy later waiting (batch native) = some (settled true) ∧
    step policy later (settled false) (batch manual) = none ∧
    step policy later (settled true) (batch native) = none ∧
    step policy {later with now := fun _ => 2} waiting (batch manual) = none ∧
    step policy {later with enabled := false} waiting (batch native) = none := by
  simp only [step,picked.2.2.1,picked.2.2.2.1,Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem liquidated (p : Population) :
    PerpsPosted.Checked policy later waiting ([.invoke manual] : List (Step p 3)) (settled false) ∧
    PerpsPosted.Checked policy later waiting ([.invoke native] : List (Step p 3)) (settled true) := by
  constructor
  · apply PerpsPosted.verified waiting_ready
    have ok : posted waiting.ledger ([.invoke manual] : List (Step p 3)) = [batch manual] := rfl
    simp only [ok,scan,scans.1,Option.bind_some]
  · apply PerpsPosted.verified waiting_ready
    have ok : posted waiting.ledger ([.invoke native] : List (Step p 3)) = [batch native] := rfl
    simp only [ok,scan,scans.2.1,Option.bind_some]

def denied := call pass (fun l _ => l.balance 10 1 == 16 * unit)

theorem rollback (p : Population) :
    (Ledger.step denied.inv.auth waiting.ledger ⟨10,.transfer 1 0 unit⟩).isSome ∧
    Ledger.run denied.inv.auth waiting.ledger denied.inv.ops = none ∧
    Ledger.commit denied.inv.auth waiting.ledger denied.inv.ops = waiting.ledger ∧
    posted waiting.ledger ([.invoke denied,.invoke manual] : List (Step p 3)) = [batch manual] :=
  ⟨rfl,rfl,rfl,rfl⟩

def owed : State 3 :=
  ⟨origin,1,⟨⟨⟨10,0,0,0⟩,0,3,3⟩,ActivePositions.Projection.empty,
    fun _ => ⟨2,2,0,⟨0,10000,0,0,3⟩⟩,2,0,1,1,1⟩⟩
def collected : State 3 :=
  ⟨Ledger.commit allow origin collect.inv.ops,1,PerpsPosted.received owed.book 1 ⟨⟨7,0,0,0⟩,3,0⟩⟩

theorem receipts :
    Ready manager owed ∧ step policy manager owed (batch collect) = some collected ∧
    step policy manager collected (batch collect) = none ∧
    collected.ledger.balance 10 2 = 3 * unit ∧ collected.book.funds.totalOwed = 0 := by
  simp only [step,picked.2.2.2.2,Option.bind_eq_bind,Option.bind_some]
  exact ⟨⟨backed,ActivePositions.init,by decide +kernel,rfl⟩,rfl,rfl,rfl,rfl⟩

end SoraSwap.PerpsPostedExamples
