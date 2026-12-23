/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmAudit
import SoraSwap.DlmmAudit

/-!
Exact reconciliation of an observed browser allowance. Split distinct
complete requests into charged and uncharged for one wallet. Uncharged
may include refused or pending calls. This is not a claim that any
request is still valid or that its allowance is transferable.
-/
namespace SoraSwap.BudgetRemainder
open RequestBook (Ticket tickets book body)
open BodyBook (Body)
open MultiSigner (Step)
open SignerTimeline (Population)
open WalletBounds (spent charges)
open Ledger (Asset State)
open PostedHistory (Policy scan posted)

variable {n : Nat} {p : Population} {s : State n} {xs : List (Step p n)} {w : Fin n}
  {assets : Bool → Asset} {d : Policy n} {allow : EffectAudit.Permits n}

def unused (s : State n) (w : Fin n) (assets : Bool → Asset) (xs : List (Step p n)) :=
  (book xs).filter fun t => decide (t ∉ tickets s w assets xs)

def remainder (s : State n) (w : Fin n) (assets : Bool → Asset) (xs : List (Step p n))
    (price : Body → Nat) := ((unused s w assets xs).map (price ∘ body)).sum

theorem partition (audit : EffectAudit.accept d.users s xs allow = true)
    (w : Fin n) (assets : Bool → Asset) :
    (tickets s w assets xs ++ unused s w assets xs).Nodup ∧
    ∀ t, t ∈ tickets s w assets xs ++ unused s w assets xs ↔ t ∈ book xs := by
  exact RequestBook.partition (RequestBook.unique audit w assets).1
    (fun _ hit => RequestBook.earlier audit hit)

theorem split (audit : EffectAudit.accept d.users s xs allow = true)
    (w : Fin n) (assets : Bool → Asset) (price : Body → Nat) :
    RequestBook.limit price xs =
      ((charges s w assets xs).map price).sum + remainder s w assets xs price := by
  rw [← RequestBook.projection,List.map_map]
  exact RequestBook.reconcile (RequestBook.unique audit w assets).1
    (fun _ hit => RequestBook.earlier audit hit) price

theorem farm {c : FarmPosted.Manager n} {start z : FarmCalls.Snapshot n}
    (initial : FarmPosted.Ready c start)
    (ok : scan (FarmPosted.step d c) (FarmPosted.clean start) (posted start.ledger xs) = some z)
    (audit : EffectAudit.accept d.users start.ledger xs allow = true)
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (away : w ≠ c.venue.treasury) (coin : Asset) :
    let price := FarmAllowance.limit d c w coin
    RequestBook.limit price xs = spent start.ledger w coin xs +
      remainder start.ledger w (fun _ => coin) xs price := by
  intro price
  have eq := FarmAudit.counted (FarmAudit.exact initial ok (WriterAudit.timed (d := d) audit)
    codec away coin)
  rw [eq]
  exact split (d := d) audit w (fun _ => coin) price

def unfilled (s : State n) (w : Fin n) (assets : Bool → Asset) (side : Bool)
    (xs : List (Step p n)) (price : Body → Nat) :=
  ((charges s w assets xs).map price).sum - spent s w (assets side) xs

theorem pool {c : LiquidityPosted.Manager n} {start z : LiquidityPosted.State n}
    (initial : LiquidityPosted.Ready c start)
    (ok : scan (LiquidityPosted.step d c) start (posted start.ledger xs) = some z)
    (audit : EffectAudit.accept d.users start.ledger xs allow = true)
    (away : w ≠ c.pool.market.vault) (side : Bool) :
    let price := DlmmBudget.cap d c w side
    let assets := c.pool.market.asset
    RequestBook.limit price xs = spent start.ledger w (assets side) xs +
      unfilled start.ledger w assets side xs price + remainder start.ledger w assets xs price := by
  intro price assets
  rw [split (d := d) audit w assets,unfilled,Nat.add_sub_of_le]
  exact (DlmmBudget.executed initial ok away side).1

end SoraSwap.BudgetRemainder
