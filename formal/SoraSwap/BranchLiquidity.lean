/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BranchPlan

/-!
Replay liquidity edits and direct or routed swaps in a single changing
pool book. Use the market after the preceding edit and the current
inventory, active bin and ledger. Approval is separate from calculation.
-/
namespace SoraSwap.BranchLiquidity
open BranchPlan (Reader Matches)
open PostedHistory (Policy Batch lookup)
open AssetPermit (Approval)
open LiquidityPosted (Manager State pool)

variable {n : Nat} {c : Manager n} {d : Policy n} {b : Batch n} {a : Approval n}
  {u v : State n}

/-- Swap pricing reads only the selected account from the directory. -/
def swap (p : SwapPosted.Pool n) (r : SwapIntent.Route) : Reader n (SwapHistory.State n) :=
  fun ρ who s t => do
    let venue := p.snapshot t
    if SwapPosted.Fixed p r t ∧ SwapContinuity.agrees p.market s venue then
      let q ← SwapIntent.price venue r (fun _ => ⟨who,fun _ => none⟩) ρ t
      let ops := SwapIntent.instructions venue r q
      let after ← Ledger.run p.market.auth s.ledger ops
      return (ops,SwapHistory.swapped s venue.pool q.amount after)
    else none

theorem swap_iff {p : SwapPosted.Pool n} {r : SwapIntent.Route} {s z : SwapHistory.State n}
    (approved : lookup d b = some a) (route : SwapIntent.route b.name = some r) :
    SwapPosted.step d p s b = some z ↔
      swap p r d.resolve (d.users a.ticket.key).account s a.ticket = some (b.ops,z) := by
  obtain ⟨k,q,_,root,issued⟩ := PostedHistory.lookup_iff.mp approved
  obtain ⟨_,rfl,rfl⟩ := issued.record
  have compile := AssetPermit.compile_iff.mpr ⟨issued.valid,issued.issued⟩
  have price : SwapIntent.price (p.snapshot a.ticket) r
      (fun _ => ⟨(d.users a.ticket.key).account,fun _ => none⟩) d.resolve a.ticket =
      SwapIntent.price (p.snapshot a.ticket) r d.users d.resolve a.ticket := rfl
  simp only [SwapPosted.step,approved,route,Option.bind_eq_bind,Option.bind_some,SwapContinuity.step,
    SwapPosted.Pool.policy,SwapPosted.item,issued.sole,compile,root,true_and,swap,price]
  split
  · rename_i fixed
    simp only [fixed,true_and]
    split
    · simp only [Option.bind_eq_some_iff]
      apply exists_congr
      intro quote
      apply and_congr_right
      intro _
      split
      · rename_i same
        simp [same,Option.bind_eq_some_iff]
      · rename_i other
        simp [other]
    simp
  · rename_i no
    simp [no]

def liquidity (c : Manager n) : Reader n (State n) := fun ρ who u t =>
  match SwapIntent.route t.signature.root with
  | none => BranchPlan.liquidity c ρ who u t
  | some r => do
    let (ops,z) ← swap (pool c u) r ρ who u.now t
    return (ops,⟨u.market,z⟩)

theorem liquidity_iff (c : Manager n) :
    Matches (liquidity c) (fun d => LiquidityPosted.step d c) (fun _ => true) := by
  intro d u b v _
  cases route : SwapIntent.route b.name with
  | none =>
    rw [BranchPlan.liquidity_iff c d u b v (by simp [route])]
    apply exists_congr
    intro a
    apply and_congr_right
    intro approved
    obtain ⟨_,_,_,root,_⟩ := PostedHistory.lookup_iff.mp approved
    simp only [liquidity,root,route]
  | some r =>
    simp only [LiquidityPosted.step,route,Option.isSome_some,ite_true]
    cases approved : lookup d b with
    | none => simp [SwapPosted.step,approved]
    | some a =>
      obtain ⟨_,_,_,root,_⟩ := PostedHistory.lookup_iff.mp approved
      simp only [Option.some.injEq,exists_eq_left',liquidity,root,route,Option.bind_eq_bind,
        Option.bind_eq_some_iff,swap_iff approved route]
      constructor
      · rintro ⟨z,paid,eq⟩
        cases eq
        exact ⟨(b.ops,z),paid,rfl⟩
      rintro ⟨⟨ops,z⟩,paid,eq⟩
      cases eq
      exact ⟨z,paid,rfl⟩

theorem forward (approved : lookup d b = some a) (ok : LiquidityPosted.step d c u b = some v) :
    liquidity c d.resolve (d.users a.ticket.key).account u a.ticket = some (b.ops,v) := by
  obtain ⟨a',seen,payment⟩ := (liquidity_iff c d u b v rfl).mp ok
  cases Option.some.inj (seen.symm.trans approved)
  exact payment

end SoraSwap.BranchLiquidity
