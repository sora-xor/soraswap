/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmProgram
import SoraSwap.FarmMonitor

/-!
Prove that the source-ordered farm transition has the same whole-call
effect as FarmCalls, including payment evidence, ledger rollback and
the amount returned by a successful sync or funding call.
-/
namespace SoraSwap.FarmRefinement
open FarmProgram
open FarmCalls (Snapshot Request Traced find Site post resize)
open FarmArithmetic (checkpoint checkpoint_eq carry)
open FarmCustody (Venue book)
open FarmJournal (Payment)
open FarmLedger (move Totals)
open Staking.Farm (Position Farm accrue reset emission)
open FarmLedger.Updates

variable {n : Nat} {v : Venue n} {s : Snapshot n} {i : Ledger.State n} {r : Request n}
  {c : Site n} {key : String} {owner : Fin n} {q : Nat}

def value (v : Venue n) (s : Snapshot n) (r : Request n) : Option Nat :=
  match r.action with
  | .syncSlot => some (emission s.farm r.height v.rate s.totals.stake)
  | .fundRewards amount => some amount
  | _ => none

theorem posted (v : Venue n) (s : Snapshot n) (y : Payment n) (out : Option Nat)
    (write : Unit → Snapshot n) (cash : (write ()).ledger = s.ledger)
    (journal : (write ()).payments = s.payments) (positive : 0 < y.amount) :
    report (transfer v s y out write) = (post v (write ()) y).map fun t => (t,out) := by
  unfold transfer post
  rw [cash,journal]
  by_cases same : y.caller = v.treasury
  · simp [same,report]
  rw [ite_eq_right same,ite_eq_left ⟨same,positive⟩]
  cases Ledger.step y.auth s.ledger (FarmJournal.operation v y) <;> rfl

private theorem increase (a : Totals) (old : Nat) (pos : 0 < q) :
    move a old (old + q) = {a with
      stake := addTotal a.stake q,
      deposited := a.deposited + q, resizes := a.resizes + 1} := by
  simp [move,addTotal,Nat.ne_of_gt pos]

private theorem decrease (a : Totals) (old : Nat) (pos : 0 < q) (enough : q ≤ old) :
    move a old (old - q) = {a with
      stake := takeTotal a.stake q,
      returned := a.returned + q, resizes := a.resizes + 1} := by
  have d : old - q ≠ old := by omega
  simp [move,takeTotal,d,Nat.sub_sub_self enough]

theorem stored (past : Traced v i s) (forward : s.farm.slot ≤ r.height)
    (hit : find key s.positions = some (owner,c)) :
    FarmAccrual.Current (FarmCalls.advance v s r.height).index c.position := by
  obtain ⟨h,_⟩ := past
  have next := FarmLedger.History.advanceSlot (FarmCustody.projection h) r.height v.rate 0
    forward (Nat.dvd_zero _)
  apply FarmAccrual.reachable next
  rw [FarmCalls.located hit,FarmCalls.rows_write]
  simp [book]

theorem deposited (v : Venue n) (s : Snapshot n) (r : Request n) (key : String) (c : Site n)
    (ok : FarmAccrual.Current (FarmCalls.advance v s r.height).index c.position) (pos : 0 < q) :
    report (deposit v s r (FarmCalls.advance v s r.height) key q c) =
      (FarmCalls.deposit v s r key q c).map fun t => (t,none) := by
  simp only [deposit,checkpoint_eq ok,carry,FarmCalls.deposit,resize,increase _ _ pos]
  rw [posted] <;> first | rfl | exact pos

theorem withdrawn (v : Venue n) (s : Snapshot n) (r : Request n) (key : String) (c : Site n)
    (ok : FarmAccrual.Current (FarmCalls.advance v s r.height).index c.position) (pos : 0 < q)
    (enough : q ≤ c.position.stake) :
    report (withdraw v s r (FarmCalls.advance v s r.height) key q c) =
      (post v (resize s (FarmCalls.advance v s r.height) key r.caller c (c.position.stake - q))
        ⟨.unstake,r.caller,q,r.auth⟩).map fun t => (t,none) := by
  simp only [withdraw,show ¬q > c.position.stake by omega,ite_false,
    checkpoint_eq ok,carry,resize,decrease _ _ pos enough]
  rw [posted] <;> first | rfl | exact pos

theorem harvested (v : Venue n) (s : Snapshot n) (r : Request n) (key : String) (c : Site n)
    (ok : FarmAccrual.Current (FarmCalls.advance v s r.height).index c.position) :
    report (harvest v s r (FarmCalls.advance v s r.height) key c) =
      (FarmCalls.payout v s r key c).map fun t => (t,none) := by
  simp only [harvest,checkpoint_eq ok,FarmCalls.payout,Cohorts.updated,reset,
    FarmCustody.reward,Pricing.down,Nat.mul_one]
  split
  · rename_i zero
    simp [post,zero,report]
  rename_i positive
  rw [posted]
  · simp only [Staking.Farm.claim,Pricing.down,Nat.mul_one]
    rfl
  · rfl
  · rfl
  exact Nat.pos_of_ne_zero positive

theorem funded (v : Venue n) (s : Snapshot n) (r : Request n)
    (pos : 0 < q) (aligned : v.tick ∣ q) :
    report (collectFunds v s r (FarmCalls.advance v s r.height) q) =
      (post v {s with
        farm := Staking.Farm.sync s.farm r.height v.rate s.totals.stake q,
        totals := {s.totals with funded := s.totals.funded + q},
        funds := FarmCustody.put s.funds r.caller q} ⟨.fund,r.caller,q,r.auth⟩).map
        fun t => (t,some q) := by
  simp only [collectFunds,aligned,ite_true]
  rw [posted] <;> first | rfl | exact pos

private theorem advanced (v : Venue n) (s : Snapshot n) (r : Request n) (cont : Farm → Nat → Outcome n) :
    advance v s r cont = if s.farm.slot ≤ r.height then
      cont (FarmCalls.advance v s r.height) (emission s.farm r.height v.rate s.totals.stake)
    else .failed .slotRewind := by
  unfold advance
  rw [FarmArithmetic.slot_eq]
  by_cases h : s.farm.slot ≤ r.height <;> simp [h,FarmCalls.advance]

theorem call (past : Traced v i s) (r : Request n) :
    report (invoke v s r) = (FarmCalls.attempt v s r).map fun t => (t,value v s r) := by
  cases action : r.action <;> simp only [invoke,FarmCalls.attempt,value,action,advanced]
  · split <;> rfl
  · rename_i amount
    by_cases empty : amount = 0
    · simp [empty,report]
    have pos := Nat.pos_of_ne_zero empty
    by_cases forward : s.farm.slot ≤ r.height
    · by_cases aligned : v.tick ∣ amount
      · simp only [empty,forward,pos,aligned,ite_false,true_and,ite_true]
        exact funded v s r pos aligned
      simp [collectFunds,empty,forward,aligned,report]
    simp [empty,forward,report]
  · rename_i key amount
    by_cases empty : amount = 0
    · simp [empty,report]
    have pos := Nat.pos_of_ne_zero empty
    by_cases forward : s.farm.slot ≤ r.height
    · simp only [empty,forward,pos,ite_false,true_and,ite_true]
      cases hit : find key s.positions with
      | none =>
        exact deposited v s r key (register s (FarmCalls.advance v s r.height).index)
          (by simp [register,FarmAccrual.Current]) pos
      | some pair =>
        obtain ⟨owner,c⟩ := pair
        simp only
        split
        · exact deposited v s r key c (stored past forward hit) pos
        rfl
    simp [empty,forward,report]
  · rename_i key amount
    unfold owned
    cases hit : find key s.positions with
    | none => rfl
    | some pair =>
      obtain ⟨owner,c⟩ := pair
      by_cases same : owner = r.caller
      · by_cases empty : amount = 0
        · simp [empty,same,report]
        have pos := Nat.pos_of_ne_zero empty
        by_cases forward : s.farm.slot ≤ r.height
        · by_cases enough : amount ≤ c.position.stake
          · simp only [empty,forward,pos,enough,same,ite_false,true_and,ite_true]
            exact withdrawn v s r key c (stored past forward hit) pos enough
          simp [empty,forward,same,withdraw,enough,Nat.lt_of_not_ge enough,report]
        simp [same,empty,forward,report]
      simp [same,report]
  · rename_i key
    unfold owned
    cases hit : find key s.positions with
    | none => rfl
    | some pair =>
      obtain ⟨owner,c⟩ := pair
      by_cases same : owner = r.caller
      · by_cases forward : s.farm.slot ≤ r.height
        · simp only [forward,same,ite_true,true_and]
          exact harvested v s r key c (stored past forward hit)
        simp [same,forward,report]
      simp [same,report]

theorem rejected (past : Traced v i s) (r : Request n) :
    (∃ why, invoke v s r = .failed why) ↔ FarmCalls.attempt v s r = none := by
  have h := call past r
  cases result : invoke v s r <;> cases hit : FarmCalls.attempt v s r <;> simp_all [report]

theorem committed (past : Traced v i s) (r : Request n) :
    commit v s r = FarmCalls.commit v s r := by
  have h := call past r
  unfold commit FarmCalls.commit
  cases result : invoke v s r <;> cases hit : FarmCalls.attempt v s r <;> simp_all [report]

theorem replay (past : Traced v i s) (rs : List (Request n)) :
    run v s rs = FarmCalls.run v s rs := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    change run v (commit v s r) rs = _
    rw [committed past]
    exact ih (s := FarmCalls.commit v s r) (FarmCalls.history past [r]).1

theorem reserve (v : Venue n) (i : Ledger.State n) (height : Nat) (rs : List (Request n)) :
    0 ≤ FarmMonitor.audit v i height rs ↔
      ∀ k, FarmPrecision.Covered v i (run v (FarmCalls.initial i height) (rs.take k)) := by
  have past : Traced v i (FarmCalls.initial i height) := ⟨_,.start height⟩
  simp only [replay past,FarmMonitor.every_prefix]

/-- The posted checker reconstructs the actor, arguments, ledger policy
    and the original history of payments for the operational call. -/
theorem applied {d : PostedHistory.Policy n} {c : FarmPosted.Manager n}
    {x : MultiSigner.Call n} {t : Snapshot n} {a : AssetPermit.Approval n}
    {method : FarmJournal.Method} {actor : Fin n} {action : FarmCalls.Action}
    (ready : FarmPosted.Ready c s) (paid : FarmPosted.Applied d c s x t a method actor action q) :
    let req : Request n := ⟨c.now a.ticket,actor,x.inv.auth,action⟩
    invoke c.venue s req = .accepted t (value c.venue s req) ∧
      FarmPrecision.Covered c.venue c.origin t := by
  let req : Request n := ⟨c.now a.ticket,actor,x.inv.auth,action⟩
  have effect : FarmCalls.attempt c.venue s req = some t := paid.executed
  have eq := call ready.1 req
  rw [effect] at eq
  refine ⟨?_,?_⟩
  · cases hit : invoke c.venue s req <;> simp [hit,report] at eq
    obtain ⟨rfl,rfl⟩ := eq
    rfl
  apply (FarmMargin.covered_iff (FarmCalls.successful ready.1 effect).1).mpr
  have cash := paid.reserve
  unfold FarmPosted.Reserve at cash
  dsimp only at cash
  unfold FarmMargin.margin FarmPrecision.table
  omega

end SoraSwap.FarmRefinement
