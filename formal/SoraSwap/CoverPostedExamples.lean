/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CoverPosted
import SoraSwap.AssetPermitExamples

/-!
A policy backed by three existing units plus one unit of premium.
The claim interval begins after the three oracle observations. They
are separate modeled executions and do not enter the payment scan.
-/
namespace SoraSwap.CoverPostedExamples
open CoverExecution (Config State Controls Call Sound Terms)
open CoverExecution.Projection (execute applyCall initial)
open AssetPermitExamples (approve network users resolve run instantiate)
open AssetPermit (Approval)
open CoverPosted (Manager Route step)
open PostedHistory (Policy Batch)

set_option exponentiation.threshold 512

def unit := 10 ^ 28
def cfg : Config 3 := ⟨0,1,10,unit⟩
def controls : Controls 3 := ⟨2,3,false,false,0,4,true,1000,5,20,2,2,unit,50⟩
def manager (height : Nat) : Manager 3 := ⟨"cover.policy_manager",cfg,controls,fun _ => height⟩
def allow : Ledger.Admit 3 := fun _ _ => true
def opening : Ledger.State 3 :=
  ⟨fun a => if a = 10 then .closed else .absent,
   fun a => if a = 10 then 4 * unit else 0,
   fun a i => if a ≠ 10 then 0 else if i = 0 then unit else if i = 1 then 3 * unit else 0⟩

def policy (a : Approval 3) : Policy 3 := ⟨network,users,resolve,[a]⟩
def batch (a : Approval 3) (ops : List (Ledger.Op 3)) : Batch 3 :=
  ⟨a.ticket.signature.root,some (a.ticket.key,a.ticket.request),ops⟩
def payment (src dst : Fin 3) (q : Nat) : List (Ledger.Op 3) := [⟨10,.transfer src dst q⟩]

def buy :=
  approve "cover.policy_manager" "register_policy" Route.buy.signature.params
    [("lower_bound","1"),("upper_bound","2"),("payout_amount","4"),("term_slots","10"),
     ("breach_duration_slots","2"),("required_observations","2"),
     ("covered_notional","20"),("premium_paid","1")]
    [.transfer (.fixed 10) .authority (.fixed 1) (.param "premium_paid")]

def withdraw :=
  approve "cover.policy_manager" "withdraw_surplus" Route.withdraw.signature.params
    [("recipient","treasury"),("amount","1")]
    [.transfer (.fixed 10) (.fixed 1) (.param "recipient") (.param "amount")]

def claim (push : Bool) (dst : Fin 3) :=
  approve "cover.policy_manager" (if push then "push_claim" else "route_claim")
    [⟨"policy_id",.integer⟩] [("policy_id","1")]
    [.transfer (.fixed 10) (.fixed 1) (.fixed dst) (.quoted (4 * unit))]

private theorem found {a : Approval 3} {ops : List (Ledger.Op 3)}
    (ok : run a = some ops) : PostedHistory.lookup (policy a) (batch a ops) = some a := by
  obtain ⟨_,issued⟩ := AssetPermit.permits_iff.mp ok
  cases List.mem_singleton.mp issued.record.1
  exact PostedHistory.lookup_iff.mpr ⟨_,_,rfl,rfl,issued⟩

theorem purchase : run buy = some (payment 0 1 unit) := by
  unfold buy
  rw [instantiate] <;> decide +kernel

theorem surplus : run withdraw = some (payment 1 2 unit) := by
  unfold withdraw
  rw [instantiate] <;> decide +kernel

theorem delivery (push : Bool) (dst : Fin 3) :
    run (claim push dst) = some (payment 1 dst (4 * unit)) := by
  cases push <;> unfold claim <;> rw [instantiate] <;> first | rfl | decide +kernel

def terms : Terms := ⟨unit,2 * unit,4 * unit,10,2,2,20 * unit,unit⟩
def issue := applyCall cfg controls allow (initial opening) 0 5 (.buy terms)
def observe (s : State 3) (height price : Nat) :=
  applyCall cfg controls allow s 2 height (.observe 1 ⟨price,height,0,1⟩)
def armed := observe issue 6 unit
def breach := observe armed 7 0
def ready := observe breach 9 0
def paid := applyCall cfg controls allow ready 0 9 (.claim 1 false)

theorem backed : Ledger.Backed opening := by
  intro a
  by_cases hit : a = 10
  · subst a; decide +kernel
  · simp [opening,hit]; rfl

theorem changes :
    step (policy buy) (manager 5) (initial opening) (batch buy (payment 0 1 unit)) = some issue ∧
    issue.reserved = 4 * unit ∧ issue.ledger.balance 10 1 = 4 * unit ∧
    (step (policy withdraw) (manager 5) (initial opening)
      (batch withdraw (payment 1 2 unit))).isSome = true ∧
    step (policy withdraw) (manager 6) issue (batch withdraw (payment 1 2 unit)) = none := by
  simp only [step,found purchase,found surplus]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def pay (s : State 3) (height : Nat) (push : Bool) (dst : Fin 3) :=
  step (policy (claim push dst)) (manager height) s
    (batch (claim push dst) (payment 1 dst (4 * unit)))

theorem claims :
    pay issue 5 false 0 = none ∧ pay breach 7 false 0 = none ∧
    pay ready 9 false 0 = some paid ∧ pay ready 9 false 2 = none ∧
    pay ready 7208 true 0 = none ∧ pay ready 7209 true 0 = some paid ∧
    paid.ledger.balance 10 0 = 4 * unit ∧ paid.reserved = 0 ∧
    pay paid 7209 true 0 = none ∧ pay paid 7209 false 0 = none := by
  simp only [pay,step,found (delivery _ _)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem lifecycle :
    CoverExecution.History cfg (initial opening) ready ∧ Sound cfg ready ∧ Sound cfg paid ∧
    ∀ s, CoverExecution.History cfg paid s → ∀ k auth actor slot push,
      execute cfg k auth s actor slot (.claim 1 push) = none := by
  have sale : CoverExecution.History cfg (initial opening) issue :=
    .next .start controls allow 0 5 (.buy terms)
  have first : CoverExecution.History cfg (initial opening) armed :=
    .next sale controls allow 2 6 (.observe 1 ⟨unit,6,0,1⟩)
  have second : CoverExecution.History cfg (initial opening) breach :=
    .next first controls allow 2 7 (.observe 1 ⟨0,7,0,1⟩)
  have history : CoverExecution.History cfg (initial opening) ready :=
    .next second controls allow 2 9 (.observe 1 ⟨0,9,0,1⟩)
  have valid := (CoverExecution.accounting (CoverExecution.initialized cfg backed) history).sound
  have ok : execute cfg controls allow ready 0 9 (.claim 1 false) = some paid := rfl
  exact ⟨history,valid,(CoverExecution.preserves valid ok).sound,
    fun _ later => CoverExecution.no_replay valid ok later⟩

end SoraSwap.CoverPostedExamples
