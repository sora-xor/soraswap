/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmLegs
import SoraSwap.DlmmForwarding

/-! For every participant except an active forwarder, each asset
balance at a transfer prefix equals the exact opening or closing
balance of that call. The posted legs select the endpoint. -/
namespace SoraSwap.DlmmLegBalances
open DlmmLegs (leg coins Transfers Ordinary)
open LiquidityPosted (Manager State)
open FundingLedger (book change)
open FundingPlan (total empty)
open Ledger (Op Asset)
open DlmmPayment (Paid)
open DlmmReturn (Notice)
open PostedHistory (Policy)
open MultiSigner (Call)

variable {n : Nat} {c : Manager n} {s t : State n} {d : Policy n}
    {r : Notice n} {x : Call n} {w : Fin n} {xs : List (Op n)} {a : Asset}

theorem silent (h : Transfers xs) (away : a ∉ coins w xs) :
    total (change (.balance a w)) xs = empty := by
  induction xs with
  | nil => rfl
  | cons o xs ih =>
    obtain ⟨src,dst,q,act⟩ := h o List.mem_cons_self
    have rest : a ∉ coins w xs := by
      intro hit
      obtain ⟨z,mem,eq⟩ := List.mem_filterMap.mp hit
      exact away (List.mem_filterMap.mpr ⟨z,List.mem_cons_of_mem _ mem,eq⟩)
    rw [total,ih (fun z mem => h z (List.mem_cons_of_mem _ mem)) rest]
    by_cases same : a = o.asset
    · have no : ¬(w = src ∨ w = dst) := fun involved =>
        away (List.mem_filterMap.mpr ⟨o,List.mem_cons_self,by simp [leg,act,involved,same]⟩)
      obtain ⟨left,right⟩ := not_or.mp no
      simp [change,same,act,Ledger.debit,Ledger.credit,left,right,FundingPlan.join,empty]
    · simp [change,same,FundingPlan.join,empty]

theorem unchanged (h : Transfers xs) (start : Ledger.State n) :
    (book start xs).supply = start.supply ∧ (book start xs).policy = start.policy := by
  have supply (b : Asset) : total (change (.supply b)) xs = empty := by
    induction xs with
    | nil => rfl
    | cons o xs ih =>
      obtain ⟨src,dst,q,act⟩ := h o List.mem_cons_self
      rw [total,ih (fun z mem => h z (List.mem_cons_of_mem _ mem))]
      by_cases same : b = o.asset <;>
        simp [change,same,act,Ledger.issued,Ledger.destroyed,FundingPlan.join,empty]
  constructor
  · funext b
    simp [book,supply,empty,FundingPlan.close]
  · clear supply
    induction xs with
    | nil => rfl
    | cons o xs ih =>
      obtain ⟨src,dst,q,act⟩ := h o List.mem_cons_self
      have eq : FundingLedger.advance start.policy o = start.policy := by
        funext b
        simp [FundingLedger.advance,act,Ledger.nextPolicy]
      simp only [book,List.foldl_cons,eq]
      exact ih (fun z mem => h z (List.mem_cons_of_mem _ mem))

def endpoint (s t : State n) (w : Fin n) (a : Asset) (xs : List (Op n)) :=
  if a ∈ coins w xs then t else s

theorem ordinary (paid : Paid d c s t x r) (role : Ordinary c r w)
    (a : Asset) (i : Nat) :
    (book s.ledger (x.inv.ops.take i)).balance a w =
      (endpoint s t w a (x.inv.ops.take i)).ledger.balance a w := by
  have all := DlmmLegs.shape paid role
  unfold endpoint
  split
  · rename_i hit
    have cut := List.take_append_drop i x.inv.ops
    have no := DlmmLegs.separate (ys := x.inv.ops.drop i) (by rw [cut]; exact all) hit
    have still := silent (fun o mem => all.1 o (List.mem_of_mem_drop mem)) no
    have eq := FundingPlan.append (change (.balance a w)) (x.inv.ops.take i) (x.inv.ops.drop i)
    rw [cut,still] at eq
    rw [paid.funding.journal.closed]
    simp [book,eq,FundingPlan.join,FundingPlan.close,empty]
  · rename_i miss
    have still := silent (fun o mem => all.1 o (List.mem_of_mem_take mem)) miss
    simp [book,still,FundingPlan.close,empty]

theorem actor (paid : Paid d c s t x r) (side : Bool) (i : Nat) :
    let a := c.pool.market.asset side
    let mid := book s.ledger (x.inv.ops.take i)
    s.ledger.balance a r.actor - mid.balance a r.actor ≤ r.terms.cap side ∧
    (a ∈ coins r.actor (x.inv.ops.take i) →
      r.terms.floor side ≤ mid.balance a r.actor - s.ledger.balance a r.actor) := by
  dsimp only
  rw [ordinary paid (.inr (.inl rfl))]
  have bound := DlmmCash.bounds paid.cash side
  unfold endpoint
  split
  · exact ⟨bound.1,fun _ => bound.2⟩
  · rename_i miss
    exact ⟨by simp,fun h => (miss h).elim⟩

theorem other (paid : Paid d c s t x r) (router : w ≠ c.pool.router)
    (pool : w ≠ c.pool.market.vault) (user : w ≠ r.actor) (a : Asset) (i : Nat) :
    (book s.ledger (x.inv.ops.take i)).balance a w = s.ledger.balance a w := by
  rw [ordinary paid (.inl router)]
  unfold endpoint
  split
  · exact paid.cash.bystander w user pool a
  · rfl

end SoraSwap.DlmmLegBalances
