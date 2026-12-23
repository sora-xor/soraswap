/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmGross

/-! Identify the individual custody movements of a paid pool call.
For the trader, vault and other wallets outside an active forwarding
role, there is at most one leg per asset. This is stronger than a
bound on gross debit or net change. -/
namespace SoraSwap.DlmmLegs
open LiquidityPosted (Manager State)
open Ledger (Op Asset)
open DlmmPayment (Paid)
open DlmmReturn (Notice)
open DlmmGross (routed)
open PostedHistory (Policy)
open MultiSigner (Call)

variable {n : Nat} {c : Manager n} {s t : State n} {d : Policy n}
    {r : Notice n} {x : Call n} {w : Fin n} {xs ys : List (Op n)}

def leg (w : Fin n) (op : Op n) : Option Asset :=
  match op.action with
  | .transfer src dst _ => if w = src ∨ w = dst then some op.asset else none
  | _ => none

def coins (w : Fin n) (xs : List (Op n)) := xs.filterMap (leg w)

def Transfers (xs : List (Op n)) :=
  ∀ o ∈ xs, ∃ src dst q, o.action = .transfer src dst q

def Ordinary (c : Manager n) (r : Notice n) (w : Fin n) :=
  w ≠ c.pool.router ∨ w = r.actor ∨ w = c.pool.market.vault ∨ routed r = false

def Shape (xs : List (Op n)) (w : Fin n) := Transfers xs ∧ (coins w xs).Nodup

theorem pair (market : SwapHistory.Market n) (src dst : Fin n) (a b : Nat) :
    Shape (LiquidityPosted.legs market src dst a b) w := by
  have diff := market.distinct
  by_cases x : 0 < a <;> by_cases y : 0 < b <;>
    by_cases z : w = src ∨ w = dst <;>
    simp [Shape,Transfers,coins,leg,LiquidityPosted.legs,Liquidity.Projection.pair,
      AuctionSettlement.Projection.leg,x,y,z,diff]

theorem direct (input output : Asset) (user vault : Fin n) (a b : Nat) (diff : input ≠ output) :
    Shape (IndexedSwap.transfers input output user vault user a b) w := by
  have eq : (w = vault ∨ w = user) = (w = user ∨ w = vault) := propext or_comm
  by_cases h : w = user ∨ w = vault <;>
    simp [Shape,Transfers,coins,leg,IndexedSwap.transfers,eq,h,diff]

theorem route (input output : Asset) (user router vault : Fin n) (a b : Nat)
    (diff : input ≠ output) (distinct : user ≠ vault) (away : w ≠ router) :
    Shape (Flows.route input output user router vault a b) w := by
  by_cases trader : w = user
  · subst w
    simp [Shape,Transfers,coins,leg,Flows.route,away,distinct,diff]
  · by_cases pool : w = vault
    · subst w
      simp [Shape,Transfers,coins,leg,Flows.route,away,trader,diff]
    · simp [Shape,Transfers,coins,leg,Flows.route,away,trader,pool]

theorem shape (paid : Paid d c s t x r) (ok : Ordinary c r w) : Shape x.inv.ops w := by
  have stable := LiquidityHistory.preserved paid.prior.2
  cases paid.basis with
  | @edit _ _ _ _ _ _ _ p order _ =>
    cases order.effect with
    | add _ _ _ _ movement _ | remove _ _ _ movement _ | collect _ _ movement _ =>
      rw [movement]
      exact pair _ _ _ _ _
  | @swap u a path q _ fixed quote =>
    let v := c.pool.snapshot a.ticket
    have order : SwapIntent.instructions v path q = x.inv.ops := quote.ordered
    rw [← order,SwapIntent.instructions]
    split
    · rename_i via
      apply route _ _ _ _ _ _ _ v.different quote.priced.outside
      have router : v.router = c.pool.router := fixed.2.1
      have vault : v.vault = c.pool.market.vault := quote.fresh.market.vault.trans stable.vault
      obtain ⟨distinct,other⟩ := quote.priced.middle via
      rcases ok with free|actor|pool|off
      · exact router.symm ▸ free
      · exact actor.symm ▸ distinct.symm
      · rw [pool,← vault]; exact other.symm
      · have name : a.ticket.signature.root = path.name := quote.entry.trans quote.name
        simp [routed,name,SwapIntent.named,via] at off
    · exact direct _ _ _ _ _ _ v.different

theorem transfers (paid : Paid d c s t x r) : Transfers x.inv.ops :=
  (shape (w := r.actor) paid (.inr (.inl rfl))).1

theorem separate (ok : Shape (xs ++ ys) w) {a : Asset} (hit : a ∈ coins w xs) :
    a ∉ coins w ys := by
  have uniq := ok.2
  rw [coins,List.filterMap_append,List.nodup_append] at uniq
  exact fun mem => uniq.2.2 a hit a mem rfl

end SoraSwap.DlmmLegs
