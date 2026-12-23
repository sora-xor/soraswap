/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OperatorPosted
import SoraSwap.PostedExamples

/-!
Two services use the same asset for bond and fee obligations. The
operator of the first service is also the vault of the second. The
starting book includes one pending unbond and its original due height.
Only synthetic approvals and ledger grants are supplied.
-/
namespace SoraSwap.OperatorPostedExamples
open AssetPermitExamples (approve instantiate)
open PostedExamples (Item call selected allow)
open OperatorPosted (Manager State Route Ready step)
open OperatorExecution (Service Task available owed)
open OperatorExecution.Projection (applyCall)
open MultiSigner (Step)
open PostedHistory (batch posted scan lookup)
open SignerTimeline (Population)

set_option exponentiation.threshold 512

def unit := 10 ^ 28

def manager : Manager 3 2 where
  address := "operators.registry"
  tick := fun _ => unit
  positive := by intro; decide
  name := fun i => if i = 0 then "relay" else "reserve"
  unique := by decide +kernel
  now := fun t => match t.method with
    | "accrue_fees" => 4
    | "bond" => 5
    | "claim_fees" => 6
    | _ => 7
  assetOps := fun _ => true

def opening : Ledger.State 3 :=
  ⟨fun a => if a = 10 then .closed else .absent,
   fun a => if a = 10 then 6 * unit else 0,
   fun a i => if a ≠ 10 then 0 else if i = 0 then 4 * unit else if i = 1 then 2 * unit else 0⟩

def relay : Service 3 :=
  ⟨⟨0,10,1,10,1,2 * unit⟩,⟨unit,unit,7,0,2 * unit,0,true,true⟩,1⟩

def reserve : Service 3 :=
  ⟨⟨2,10,0,10,0,unit⟩,⟨unit,0,0,unit,unit,unit,true,false⟩,1⟩

def start : State 3 2 :=
  ⟨⟨opening,some 4,fun i => if i = 0 then some relay else some reserve⟩,3⟩

theorem ready : Ready manager start := by
  constructor
  · constructor
    · intro a
      by_cases hit : a = 10
      · subst a; decide +kernel
      · simp [start,opening,hit]; rfl
    · unfold OperatorExecution.Limit; decide +kernel
    · intro i y found
      by_cases same : i = 0
      · simp only [start,same,ite_true,Option.some.injEq] at found
        subst y
        refine ⟨by decide +kernel,by decide +kernel,?_⟩
        unfold Staking.Operator.Sound
        decide +kernel
      · simp only [start,same,ite_false,Option.some.injEq] at found
        subst y
        refine ⟨by decide +kernel,by decide +kernel,?_⟩
        unfold Staking.Operator.Sound
        decide +kernel
  · intro a i
    by_cases hit : a = 10
    · subst a
      have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases cases with rfl | rfl | rfl <;> decide +kernel
    · have empty (j : Fin 2) : ((start.book.book j).map (OperatorExecution.allocation a i)).getD 0 = 0 := by
        by_cases same : j = 0 <;>
          simp [start,same,OperatorExecution.allocation,OperatorExecution.amountAt,relay,reserve,hit]
      have zero (js : List (Fin 2)) : (js.map fun _ => 0 : List Nat).sum = 0 := by
        induction js <;> simp_all
      simp only [owed,empty,zero,Nat.zero_le]

def accrue : Item :=
  ⟨approve "operators.registry" "accrue_fees" Route.accrue.signature.params
    [("service","relay"),("amount","1")]
    [.transfer (.fixed 10) .authority (.fixed 1) (.param "amount")],
   [⟨10,.transfer 0 1 unit⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def bond : Item :=
  ⟨approve "operators.registry" "bond" Route.bond.signature.params
    [("service","relay"),("amount","1")]
    [.transfer (.fixed 10) .authority (.fixed 1) (.param "amount")],
   [⟨10,.transfer 0 1 unit⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def claim : Item :=
  ⟨approve "operators.registry" "claim_fees" Route.claim.signature.params [("service","relay")]
    [.transfer (.fixed 10) (.fixed 1) .authority (.quoted unit)],
   [⟨10,.transfer 1 0 unit⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def withdraw : Item :=
  ⟨approve "operators.registry" "withdraw_bond" Route.withdraw.signature.params [("service","relay")]
    [.transfer (.fixed 10) (.fixed 1) .authority (.quoted unit)],
   [⟨10,.transfer 1 0 unit⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def items := [accrue,bond,claim,withdraw]
def policy := PostedExamples.policy items
def fee := call accrue
def deposit := call bond
def collect := call claim
def pay := call withdraw

theorem picked :
    lookup policy (batch fee) = some accrue.approval ∧
    lookup policy (batch deposit) = some bond.approval ∧
    lookup policy (batch collect) = some claim.approval ∧
    lookup policy (batch pay) = some withdraw.approval := by
  have distinct : (policy.approvals.map PostedExamples.method).Nodup := by decide +kernel
  exact ⟨selected distinct (.head _),selected distinct (.tail _ (.head _)),
    selected distinct (.tail _ (.tail _ (.head _))),
    selected distinct (.tail _ (.tail _ (.tail _ (.head _))))⟩

def act (s : State 3 2) (slot : Nat) (task : Task) : State 3 2 :=
  ⟨(applyCall manager.tick ⟨0,slot,fun _ => true,allow⟩ s.book (.act 0 task)).state,slot⟩

def accrued := act start 4 (.accrue unit)
def bonded := act accrued 5 (.bond unit)
def claimed := act bonded 6 .claim
def paid := act claimed 7 .withdraw

theorem steps :
    step policy manager start (batch fee) = some accrued ∧
    step policy manager accrued (batch deposit) = some bonded ∧
    step policy manager bonded (batch collect) = some claimed ∧
    step policy manager claimed (batch pay) = some paid := by
  simp only [step,picked.1,picked.2.1,picked.2.2.1,picked.2.2.2,Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem balances :
    available .fees accrued.book 0 = unit ∧
    (bonded.book.book 0).map (fun y => y.funds.jailed) = some false ∧
    available .fees claimed.book 0 = 0 ∧ available .pending claimed.book 0 = unit ∧
    available .pending paid.book 0 = 0 ∧ available .fees paid.book 1 = unit ∧
    paid.ledger.balance 10 0 = 4 * unit ∧ paid.ledger.balance 10 1 = 2 * unit ∧
    owed paid.book 10 0 = 2 * unit ∧ owed paid.book 10 1 = 2 * unit ∧
    paid.ledger.supply 10 = 6 * unit :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Another bond has enough nominal balance and satisfies the registry
    guards. The payer's remaining two units already back the second
    service, so the free-balance check must reject the new allocation. -/
theorem allocated :
    bonded.ledger.balance 10 0 = 2 * unit ∧ owed bonded.book 10 0 = 2 * unit ∧
    (Ledger.run allow bonded.ledger deposit.inv.ops).isSome = true ∧
    (OperatorExecution.Projection.execute manager.tick
      (OperatorPosted.context manager bond.approval.ticket 0 allow)
      bonded.book (.act 0 (.bond unit))).isSome = true ∧
    step policy manager bonded (batch deposit) = none := by
  simp only [step,picked.2.1]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem refused :
    step policy manager accrued (batch collect) = none ∧
    step policy {manager with now := fun _ => 6} claimed (batch pay) = none ∧
    step policy {manager with assetOps := fun _ => false} claimed (batch pay) = none ∧
    step policy {manager with now := fun _ => 4} bonded (batch collect) = none ∧
    step policy manager claimed (batch collect) = none ∧
    step policy manager paid (batch pay) = none := by
  simp only [step,picked.2.2.1,picked.2.2.2]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def denied := call claim (fun _ _ => false)

def history (p : Population) : List (Step p 3) :=
  [.invoke fee,.invoke deposit,.invoke denied,.invoke collect,.invoke pay]

theorem rollback (p : Population) :
    Ledger.run denied.inv.auth bonded.ledger denied.inv.ops = none ∧
    Ledger.commit denied.inv.auth bonded.ledger denied.inv.ops = bonded.ledger ∧
    posted start.ledger (history p) = [batch fee,batch deposit,batch collect,batch pay] :=
  ⟨rfl,rfl,rfl⟩

theorem replay (p : Population) :
    scan (step policy manager) start (posted start.ledger (history p)) = some paid ∧
    MultiSigner.ledger start.ledger (history p) = paid.ledger := by
  refine ⟨?_,rfl⟩
  simp only [(rollback p).2.2,scan,steps.1,steps.2.1,steps.2.2.1,steps.2.2.2,Option.bind_some]

theorem checked (p : Population) : OperatorPosted.Checked policy manager start (history p) paid :=
  OperatorPosted.verified ready (replay p).1

theorem duplicate (p : Population) :
    (Ledger.run allow paid.ledger pay.inv.ops).isSome = true ∧
    scan (step policy manager) start
      (posted start.ledger (history p ++ [.invoke pay])) = none := by
  refine ⟨rfl,?_⟩
  rw [PostedHistory.append,(replay p).2,PostedHistory.scan_append,(replay p).1]
  have last : posted paid.ledger ([.invoke pay] : List (Step p 3)) = [batch pay] := rfl
  rw [last]
  simp only [Option.bind_some,scan,refused.2.2.2.2.2,Option.bind_none]

end SoraSwap.OperatorPostedExamples
