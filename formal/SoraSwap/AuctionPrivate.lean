/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionGrid
import SoraSwap.PrivateCalls
import SoraSwap.PrivateFrame

/-! The two totals_at_tick call sites share a three-word ABI, a fixed
    order snapshot and a fixed pair of scales during a price search. -/
namespace SoraSwap.AuctionPrivate

open PrivateFrame (Tables publish)
open AuctionGrid (Image Extends spec)
open AuctionClose.Projection (Grid)
open AuctionErrors.Projection (Cause)
open AuctionTotals.Projection (Totals)

def tables : Tables 3 3 where
  capacity := 304 / 8
  input := 248 / 8
  output := 272 / 8
  inputsFit := by decide
  resultsFit := by decide
  disjoint := by decide

theorem fields (mem : Nat → Nat) (v : Totals) :
    let after := publish mem tables.output [v.bid, v.ask, v.volume]
    (∀ i, i < 3 → after (tables.input+i) = mem (tables.input+i)) ∧
    (∀ i, tables.capacity ≤ i → after i = mem i) ∧
    after 34 = v.bid ∧ after 35 = v.ask ∧ after 36 = v.volume := by
  obtain ⟨a,b,c⟩ := PrivateFrame.isolated mem [v.bid,v.ask,v.volume] tables
  exact ⟨a,b,c 0 (by simp), c 1 (by simp), c 2 (by simp)⟩

/-- The price sweep biases stack addresses by 32 bytes. -/
theorem scan (i : Nat) :
    AuctionSweep.supplied.frame (32 + 8*i) =
      publish (fun j => AuctionSweep.start.frame (32 + 8*j)) tables.output
        [.bid,.ask,.volume] i := by
  simp only [AuctionSweep.supplied,AuctionSweep.store,publish,tables]
  simp only [show 320 = 32 + 8*i ↔ i = 272 / 8 + 1 + 1 by omega,
    show 312 = 32 + 8*i ↔ i = 272 / 8 + 1 by omega,
    show 304 = 32 + 8*i ↔ i = 272 / 8 by omega]
  by_cases v : i = 272 / 8 + 1 + 1 <;> by_cases a : i = 272 / 8 + 1 <;>
    by_cases b : i = 272 / 8 <;> simp_all

/-- The optional midpoint call uses byte positions without a bias. -/
theorem midpoint (s : AuctionFinish.State) (i : Nat) :
    let t := AuctionFinish.spill (AuctionFinish.spill (AuctionFinish.spill s
      272 (.qty .bid)) 280 (.qty .ask)) 288 (.qty .volume)
    t.frame (8*i) = publish (fun j => s.frame (8*j)) tables.output
      [.qty .bid,.qty .ask,.qty .volume] i := by
  simp only [AuctionFinish.spill,publish,tables]
  simp only [show 8*i = 288 ↔ i = 272 / 8 + 1 + 1 by omega,
    show 8*i = 280 ↔ i = 272 / 8 + 1 by omega,
    show 8*i = 272 ↔ i = 272 / 8 by omega]
  by_cases v : i = 272 / 8 + 1 + 1 <;> by_cases a : i = 272 / 8 + 1 <;>
    by_cases b : i = 272 / 8 <;> simp_all

abbrev Tick := { t : Nat // 0 < t }
abbrev Plan (R : Type) := PrivateCalls.Plan Tick Totals Cause R

/-- With a fixed book and grid, no equality on a zero tick or on a
    fabricated return after an error is needed to compose the caller. -/
theorem composed {i : Image} {g : Grid} {read : AuctionSweep.Read}
    (runs : Extends i g read) {R : Type} {p q : Plan R}
    (caller : PrivateCalls.Compared p q) :
    PrivateCalls.execute (fun t : Tick => spec i g t.val) p =
      PrivateCalls.execute (fun t : Tick => read t.val) q := by
  apply PrivateCalls.compose ⟨0,0,0⟩ _ caller
  intro t
  exact Option.some.inj ((AuctionGrid.supplied i g t.val t.property).symm.trans
    (runs t.val t.property))

end SoraSwap.AuctionPrivate
