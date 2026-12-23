/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SwapIntent

/-!
Relate a reviewed settlement to the pool's inventory. Use one snapshot
of the pre-trade state and the same assets, vault and admission function
for the transfer trace. The current model excludes interleaved liquidity
changes. A routed call consists of two outside legs around one pool swap.
-/
namespace SoraSwap.SwapIntent
open SwapHistory (Market State History Snapshot Sound swapped)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open MultiSigner (Directory)

variable {n : Nat} {m : Market n} {s start : State n} {after : Ledger.State n}
  {d : Venue n} {r : Route} {users : Directory} {ρ : Resolution n} {t : Ticket} {q : Quote n}

structure Corresponds (d : Venue n) (m : Market n) (s : State n) : Prop where
  assets : d.asset = m.asset
  vault : d.vault = m.vault
  snapshot : Snapshot m s d.pool

theorem Priced.extend (p : Priced d r users ρ t q)
    (market : Corresponds d m s) (hist : History m start s)
    (ran : Ledger.run m.auth s.ledger (instructions d r q) = some after) :
    History m start (swapped s d.pool q.amount after) := by
  have outside := p.outside
  rw [market.vault] at outside
  simp only [instructions,Venue.input,Venue.output,Venue.base,market.assets,market.vault] at ran
  split at ran
  · rename_i via
    have mid := p.middle via
    rw [market.vault] at mid
    have full : r.full = true := by cases r <;> first | rfl | contradiction
    have exec := p.executed
    rw [full] at exec
    exact (SwapHistory.routed hist market.snapshot exec outside mid.2 mid.1 ran).1
  · exact .swap hist market.snapshot p.executed outside outside ran

/-- Conservation and the actual per-bin fee coverage inherited by
    replaying a checked swap from a sound pool history. -/
theorem Priced.inventory (p : Priced d r users ρ t q)
    (market : Corresponds d m s) (initial : Sound m start) (hist : History m start s)
    (ran : Ledger.run m.auth s.ledger (instructions d r q) = some after) :
    let next := swapped s d.pool q.amount after
    Sound m next ∧ Settlement d r q s.ledger after ∧
    SwapExecution.Report d.pool q.amount q.minimum q.used q.paid r.full ∧
    (∀ k side, (next.inventory k side).total = (s.inventory k side).total ∧
      (next.inventory k side).positions = (s.inventory k side).positions) ∧
    (∀ asset, after.supply asset = s.ledger.supply asset) ∧
    ∀ side,
      let bins := SwapHistory.book m.keys next.inventory side
      after.balance (d.asset side) d.vault =
        m.initial.balance (d.asset side) d.vault + BinLedger.assets bins ∧
      m.initial.balance (d.asset side) d.vault * BinFees.scale + BinLedger.obligations bins ≤
        after.balance (d.asset side) d.vault * BinFees.scale := by
  have before := (SwapHistory.preserved initial hist).1
  have single := p.extend market .first ran
  obtain ⟨sound,pos,supply,_⟩ := SwapHistory.preserved before single
  refine ⟨sound,p.settled ran,p.fills (SwapHistory.links before market.snapshot),pos,supply,?_⟩
  intro side
  rw [market.assets,market.vault]
  have funds := SwapHistory.custody before single side
  exact ⟨funds.1,funds.2.1⟩

end SoraSwap.SwapIntent
