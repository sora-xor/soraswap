/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TwammPosted
import SoraSwap.LiquidityPostedExamples

/-!
Synthetic owner who is also the router. The hook and pool are separate.
After one full slice the owner cancels, recovers the unspent input and
claims the output. All four router transfers commit in one batch.
-/
namespace SoraSwap.TwammPostedExamples
open TwammIndexed (Manager State Ready)
open TwammPosted (Route step)
open SwapIntentExamples (amount received)
open SwapContinuityExamples (market before opening genesis seed)
open AssetPermitExamples (approve instantiate)
open PostedExamples (Item call selected allow)
open PostedHistory (lookup batch posted scan)
open MultiSigner (Step)
open SignerTimeline (Population)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512

def manager : Manager 3 where
  address := "dlmm_hooks.hook_manager"
  market := market
  venue := ⟨2,0,1,by decide,by decide⟩
  bound := ⟨rfl,by decide⟩
  terms := before.pool.cfg
  impact := 0
  limit := 1
  limits := by decide
  origin := opening.ledger
  cadence := 1
  positive := by decide
  most := 2
  quota := by decide
  wait := 10
  skips := 3
  bounds := by decide
  minimum _ := 1
  withdrawal := false
  enabled := true
  config := some true
  allow _ _ := true
  identify name := if name = "order" then some 7 else none
  name _ := "order"
  inverse := by
    intro raw i eq
    split at eq
    · exact Eq.symm (by assumption)
    · contradiction
  now t := if t.signature.root = Route.schedule.name then 0 else 1
  assetOps _ := true

def order := TwammPosted.order manager 0 (2 * amount) amount 1 (2 * received) 1 1

def ticket : TwammCustody.Ticket manager.venue :=
  ⟨0,order,rfl,by decide,10,11,by decide,0,10,0,by decide +kernel⟩

def initial := {opening with cache := LiquidityPostedExamples.cache}
def start : State manager :=
  ⟨initial,TwammSlots.Projection.empty,[],fun _ => ticket,fun _ => true,
    fun _ => Twamm.initial order,0,0,1,0⟩

theorem ready : Ready manager start := by
  have backed : Ledger.Backed genesis := by
    intro a
    by_cases h : a = 10
    · subst a; decide +kernel
    by_cases g : a = 11
    · subst a; decide +kernel
    · simp [genesis,SwapContinuityExamples.cash,h,g]; rfl
  have cache : SwapContinuityExamples.cache = LiquidityPostedExamples.cache := by
    rw [SwapContinuityExamples.cache,LiquidityPostedExamples.insert]
    rfl
  have sound : SwapHistory.Sound market initial := by
    unfold initial opening
    rw [← cache]
    exact SwapContinuityExamples.sound
  refine ⟨Ledger.batch_preserves allow seed backed,sound,⟨by decide,?_⟩,
    .empty,TwammSlots.init,by simp [start],?_,?_,?_⟩
  · intro k price hit
    change (if k = 5 then some (161051 * 10^23) else none) = some price at hit
    split at hit
    · cases hit; decide
    · contradiction
  · intro i; simp [start,TwammSlots.Projection.empty]
  · simp [start]
  · simp [start]

def schedule : Item :=
  ⟨approve "dlmm_hooks.hook_manager" "schedule_twamm" Route.schedule.signature.params
     [("order_id","order"),("total_in","2.5"),("slice_in","1.25"),("input_is_base","1"),
      ("min_total_out","4"),("start_slot","1"),("interval_slots","1")]
     [.transfer (.fixed 10) .authority (.fixed 2) (.param "total_in")],
   [⟨10,.transfer 0 2 (2 * amount)⟩],
   ⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def tick : Item :=
  ⟨approve "dlmm_hooks.hook_manager" "native_twamm_tick" [] []
     [.transfer (.fixed 10) (.fixed 2) (.fixed 0) (.quoted amount),
      .transfer (.fixed 10) (.fixed 0) (.fixed 1) (.quoted amount),
      .transfer (.fixed 11) (.fixed 1) (.fixed 0) (.quoted received),
      .transfer (.fixed 11) (.fixed 0) (.fixed 2) (.quoted received)],
   Flows.route 10 11 2 0 1 amount received,
   ⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def cancel : Item :=
  ⟨approve "dlmm_hooks.hook_manager" "cancel_twamm" Route.cancel.signature.params
     [("order_id","order")] [.transfer (.fixed 10) (.fixed 2) .authority (.quoted amount)],
   [⟨10,.transfer 2 0 amount⟩],
   ⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def claim : Item :=
  ⟨approve "dlmm_hooks.hook_manager" "claim_twamm" Route.claim.signature.params
     [("order_id","order")] [.transfer (.fixed 11) (.fixed 2) .authority (.quoted received)],
   [⟨11,.transfer 2 0 received⟩],
   ⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def items := [schedule,tick,cancel,claim]
def policy := PostedExamples.policy items
def fund := call schedule
def swap :=
  let x := call tick
  let pair := AssetAccess.Plan.both (.write .transfer) (.write .transfer)
  {x with inv := {x.inv with entry := {x.inv.entry with plan := .both pair pair}}}
def refund := call cancel
def pay := call claim
def denied := call claim (fun _ _ => false)

theorem picked :
    lookup policy (batch fund) = some schedule.approval ∧
    lookup policy (batch swap) = some tick.approval ∧
    lookup policy (batch refund) = some cancel.approval ∧
    lookup policy (batch pay) = some claim.approval := by
  have distinct : (policy.approvals.map PostedExamples.method).Nodup := by decide +kernel
  exact ⟨selected (items := items) (i := schedule) distinct (.head _),
    selected (items := items) (i := tick) distinct (.tail _ (.head _)),
    selected (items := items) (i := cancel) distinct (.tail _ (.tail _ (.head _))),
    selected (items := items) (i := claim) distinct (.tail _ (.tail _ (.tail _ (.head _))))⟩

def funded : State manager :=
  TwammIndexed.place start 7 ticket true 0 (Ledger.commit allow start.ledger fund.inv.ops)

def plan : TwammOnline.Plan 3 :=
  match TwammIndexed.prepare funded 1 with
  | .ready p => p
  | .stopped _ => ⟨funded.pool,fun _ => 0,[],[],[],[]⟩

def traded : State manager :=
  TwammIndexed.publish funded 1 plan (Ledger.commit allow funded.ledger swap.inv.ops)

def returned : State manager :=
  TwammIndexed.close traded 7 false 1 (Ledger.commit allow traded.ledger refund.inv.ops)

def paid : State manager :=
  TwammIndexed.claim returned 7 1 (Ledger.commit allow returned.ledger pay.inv.ops)

theorem begun : step policy manager start (batch fund) = some funded := by
  simp only [step,picked.1,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem batch_paid : TwammIndexed.prepare funded 1 = .ready plan ∧ plan.ops = swap.inv.ops :=
  ⟨rfl,rfl⟩

theorem steps :
    step policy manager funded (batch swap) = some traded ∧
    step policy manager traded (batch refund) = some returned ∧
    step policy manager returned (batch pay) = some paid := by
  simp only [step,picked.2.1,picked.2.2.1,picked.2.2.2,Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl,rfl⟩

theorem balances :
    (traded.state 7).remaining = amount ∧ (traded.state 7).executedOut = received ∧
    traded.last = 1 ∧ traded.processed = 1 ∧ traded.slots.count = 1 ∧
    paid.slots.count = 0 ∧ paid.slots.owner 7 = some 0 ∧
    (paid.state 7).claimed = received ∧ (paid.state 7).status = .cancelled ∧
    paid.ledger.balance 10 0 = amount ∧ paid.ledger.balance 11 0 = received ∧
    paid.ledger.balance 10 2 = 0 ∧ paid.ledger.balance 11 2 = 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem refused :
    step policy manager traded (batch swap) = none ∧
    step policy manager traded (batch pay) = none ∧
    step policy manager returned (batch refund) = none ∧
    step policy manager paid (batch pay) = none ∧
    TwammPosted.execute traded 1 1 refund.inv.ops (.close 7 false) = none ∧
    TwammPosted.execute traded 1 1 refund.inv.ops (.close 7 true) = none := by
  simp only [step,picked.2.1,picked.2.2.1,picked.2.2.2,Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def history (p : Population) : List (Step p 3) :=
  [.invoke fund,.invoke swap,.invoke refund,.invoke denied,.invoke pay]

def deniedRouter :=
  let admission : Ledger.Admit 3 := fun _ op => decide (op ≠ ⟨11,.transfer 0 2 received⟩)
  {swap with inv := {swap.inv with auth := admission}}

theorem rollback (p : Population) :
    (Ledger.run deniedRouter.inv.auth funded.ledger (swap.inv.ops.take 3)).isSome = true ∧
    Ledger.run deniedRouter.inv.auth funded.ledger swap.inv.ops = none ∧
    Ledger.commit deniedRouter.inv.auth funded.ledger swap.inv.ops = funded.ledger ∧
    Ledger.commit denied.inv.auth returned.ledger denied.inv.ops = returned.ledger ∧
    posted start.ledger (history p) = [batch fund,batch swap,batch refund,batch pay] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem replay (p : Population) :
    scan (step policy manager) start (posted start.ledger (history p)) = some paid ∧
    MultiSigner.ledger start.ledger (history p) = paid.ledger := by
  refine ⟨?_,rfl⟩
  simp only [(rollback p).2.2.2.2,scan,begun,steps.1,steps.2.1,steps.2.2,Option.bind_some]

theorem checked (p : Population) : TwammPosted.Checked policy manager start (history p) paid :=
  TwammPosted.verified ready (replay p).1

def twice (p : Population) : List (Step p 3) := [.invoke fund,.invoke swap,.invoke swap]

/-- The second tick can pay all four legs but the cadence forbids it.
    At the next slot it can run, retiring the same order without a refund. -/
theorem duplicate (p : Population) :
    (Ledger.run allow traded.ledger swap.inv.ops).isSome = true ∧
    scan (step policy manager) start (posted start.ledger (twice p)) = none := by
  have all : posted start.ledger (twice p) = [batch fund,batch swap,batch swap] := rfl
  refine ⟨rfl,?_⟩
  simp only [all,scan,begun,steps.1,refused.1,Option.bind_some,Option.bind_none]

def finalTick := TwammPosted.execute traded 0 2 swap.inv.ops .tick

theorem next_slot :
    finalTick.isSome = true ∧
    let final := (finalTick.map Subtype.val).getD traded
    final.slots.count = 0 ∧ (final.state 7).status = .finished ∧
    (final.state 7).executedOut = 2 * received ∧ (final.state 7).remaining = 0 ∧
    (final.pool.inventory 5 true).reserve = 2 * amount ∧
    (final.pool.inventory 5 false).reserve = received :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end SoraSwap.TwammPostedExamples
