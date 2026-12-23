"""Kernel checks for funded and rolled-back DLMM deposits on a synthetic ledger."""
from pathlib import Path
import subprocess
import unittest

from lean_test_support import build_lean_modules


FORMAL = Path(__file__).resolve().parents[1] / "formal"

PROGRAM = """
import SoraSwap.DepositHistory
import SoraSwap.TwammExample
open SoraSwap SoraSwap.DepositHistory
open SoraSwap.TwammExample (u auth cache0 cache slot minted)

namespace DepositFixture

-- The shared example, with 2,000 units of each asset for the second LP.
def opening : Ledger.State 5 :=
  ⟨fun a => if a < 2 then .unlimited else .absent,
   fun a => if a < 2 then 3000*u else 0,
   fun a i => if a < 2 then (if i = 4 then 1000*u else if i = 3 then 2000*u else 0) else 0⟩
theorem opening_backed : Ledger.Backed opening := by
  intro a
  by_cases registered : a < 2 <;> simp only [opening,registered,↓reduceIte] <;> decide
def emptyMarket : SwapHistory.Market 5 := {TwammExample.emptyMarket with initial := opening}
def origin := Ledger.commit auth opening TwammExample.seed

-- Exercise the conditional fold at the first break, inside the loop and
-- at exhaustion. The final path uses the link after the last step.
def searchAt (goal : Int) :=
  DepositLoops.merge ((DepositLoops.search (· + 1) goal).exits 64 0 true true)
example : searchAt 0 = some (0,1) := by decide
example : searchAt 35 = some (34,35) := by decide
example : searchAt 100 = some (64,65) := by decide
-- Even if the last lookup returns the target, its old forward link is unused.
example : BinIndex.scan (DepositLoops.erase (· + 1) 65) 65 64 0 = (64,65) := by decide
example : DepositLoops.mergedPrice 1 100 = some (BinPrice.factor 100) := by decide
example : DepositLoops.mergedPrice (-1) 100 =
    some (BinPrice.inverse (BinPrice.factor 100)) := by decide
example : DepositLoops.mergedPrice 200000 100000 = none := by decide

def cfg : LiquidityHistory.Config 5 :=
  ⟨0,100,4,2,fun _ i => if i = 1 then 3 else 4,1,1,by decide,by decide⟩
def params : Parameters 5 := ⟨cfg,10000,0,by decide⟩
def initial := LiquidityHistory.empty emptyMarket cache0
theorem reached : LiquidityHistory.History params.cfg emptyMarket emptyMarket initial :=
  .init (user := 4) rfl rfl (by decide)

-- Bootstrap without a prior allocation, a supplied row or a price argument.
def first := seed (4 : Fin 5) 0 0 (1000*u) (1000*u)
def plan : Plan := ⟨cache,10^28,slot,slot,⟨2000*u,0,0⟩⟩
theorem firstQuote : preview params initial first = some plan := by
  exact Option.bind_eq_some_iff.mpr ⟨_, minted.1, rfl⟩

def funded := result initial first plan origin
def market := LiquidityHistory.ensureKeys emptyMarket 0 (by decide)
theorem firstPaid : execute params emptyMarket initial first = some (funded, 2000*u) :=
  Option.bind_eq_some_iff.mpr ⟨_, firstQuote, rfl⟩
example : applyPlan emptyMarket initial first (previewWith DepositLoops.insert params initial first)
    = some (funded, 2000*u) := (merged_execution ..).trans firstPaid
theorem seeded : LiquidityHistory.History params.cfg emptyMarket market funded :=
  (correct reached (by decide) firstPaid).1

-- A skipped slot cannot allocate a name. With slot zero reserved, only
-- the executor's launchpad call can use this otherwise valid seed.
example : preview params initial {first with slot := 1} = none := rfl
def launchParams := {params with cfg := {cfg with reservedSlot := 0}}
def launch := launchpad launchParams.cfg 4 (1000*u) (1000*u)
example : execute launchParams emptyMarket initial launch = some (funded, 2000*u) := by
  have quote : preview launchParams initial launch = some plan :=
    Option.bind_eq_some_iff.mpr ⟨_, minted.1, rfl⟩
  exact Option.bind_eq_some_iff.mpr ⟨_, quote, rfl⟩
example : execute launchParams emptyMarket initial first = none := by
  have start : LiquidityHistory.History launchParams.cfg emptyMarket emptyMarket initial :=
    .init (user := 4) rfl rfl (by decide)
  cases ok : execute launchParams emptyMarket initial first with
  | none => rfl
  | some out =>
    obtain ⟨s, shares⟩ := out
    have impossible : false = true := (correct start (by decide) ok).2.reserved.mpr ⟨rfl,rfl⟩
    contradiction

-- The second LP deposits base only and pays part of it as a composition fee.
abbrev minted2 : Nat := 14956709956709956
abbrev fee2 : Nat := 43290043290044
def join : Order 5 := ⟨3,0,1,1500*u,0,1495*u,false⟩
def next (d : Bool) := LiquidityHistory.newSide (funded.inventory 0 d)
def second : Plan := ⟨cache,10^28,next true,next false,⟨minted2,fee2,0⟩⟩
def proposal : Liquidity.Request := ⟨1500*u,0,1,1,10^28,10000,0,1495*u,0,0⟩
def rawValue (b q price : Nat) := b * price + q * 10^28
theorem charge : Liquidity.Projection.terms proposal (1000*u) (1000*u) (2000*u) = ⟨minted2,fee2,0⟩ := by
  have eq : BinFees.value = rawValue := by
    funext b q price
    simp [BinFees.value, BinFees.scale_value, rawValue]
  unfold Liquidity.Projection.terms
  rw [eq]
  simp [u, rawValue, proposal, Pricing.down, Pricing.up, BinFees.composition]
theorem secondQuote : preview params funded join = some second := by
  have accepted : Liquidity.Projection.accept proposal (1000*u) (1000*u) (2000*u) = some ⟨minted2,fee2,0⟩ := by
    unfold Liquidity.Projection.accept
    rw [charge]
    simp [u, minted2, BinFees.value, BinFees.scale_value, proposal, Pricing.down]
  exact Option.bind_eq_some_iff.mpr ⟨_, accepted, rfl⟩

-- A deposit whose position would stay below the pool's minimum is refused.
def small : Order 5 := {join with base := 100*u, minimum := 0}
def smallTerms : Liquidity.Terms := ⟨995189995189995,4810004810005,0⟩
example : preview params funded small = none := by
  have eq : BinFees.value = rawValue := by
    funext b q price
    simp [BinFees.value, BinFees.scale_value, rawValue]
  have accepted : Liquidity.Projection.accept
      {proposal with base := 100*u, minimum := 0} (1000*u) (1000*u) (2000*u) =
        some smallTerms := by
    unfold Liquidity.Projection.accept Liquidity.Projection.terms
    rw [eq]
    simp [u, smallTerms, rawValue, proposal, Pricing.down, Pricing.up, BinFees.composition]
  exact Option.bind_eq_none_iff.mpr fun t ok => by
    rw [← Option.some.inj (accepted.symm.trans ok)]
    rfl

def finalLedger := Ledger.commit market.auth funded.ledger [⟨0,.transfer 3 0 (1500*u)⟩]
def joined := result funded join second finalLedger
theorem secondPaid : execute params market funded join = some (joined, minted2) :=
  Option.bind_eq_some_iff.mpr ⟨_, secondQuote, rfl⟩
example : Funded market funded join := (succeeds.mp ⟨_,secondPaid⟩).2
example : Receipt params market funded joined join minted2 :=
  (correct seeded (by decide) secondPaid).2
example (d : Bool) : (position joined join d).shares = (position funded join d).shares + minted2 :=
  (correct seeded (by decide) secondPaid).2.exact.1 d
example : (position joined first true).shares = 2000*u ∧ (position joined join true).shares = minted2 ∧
    (joined.inventory 0 true).total = 2000*u + minted2 ∧ (joined.inventory 0 true).reserve = 2500*u - fee2 ∧
    (joined.inventory 0 true).pot = fee2 ∧ joined.ledger.balance 0 0 = 2500*u ∧
    joined.ledger.balance 0 3 = 500*u ∧ joined.ledger.balance 1 3 = 2000*u :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
example : Ledger.Backed joined.ledger :=
  LiquidityHistory.ledger_backed (correct seeded (by decide) secondPaid).1
    opening_backed

-- Refuse quote only after the first debit. Neither transfer, the new
-- position nor the proposed cache insertion commits.
def gated := {emptyMarket with auth := fun s op => !(op.asset == 1 && s.balance 0 4 == 0)}
def base : Ledger.Op 5 := ⟨0,.transfer 4 0 (1000*u)⟩
def quote : Ledger.Op 5 := ⟨1,.transfer 4 0 (1000*u)⟩
def mid := Ledger.commit gated.auth opening [base]
example : gated.auth opening quote = true ∧ Ledger.step gated.auth opening base = some mid ∧
    Ledger.step gated.auth mid quote = none := ⟨rfl, rfl, rfl⟩
example : execute params gated initial first = none := by
  rw [execute, firstQuote]
  rfl
example : applyPlan gated initial first (previewWith DepositLoops.insert params initial first)
    = none := by
  rw [merged_execution, execute, firstQuote]
  rfl
example : commit params gated initial first = (initial, 0) :=
  (rejected (by decide)).mpr (.inr (fun h => by
    have refused : false = true := (h.2.2.2.2 mid rfl).1
    contradiction))

end DepositFixture
"""


class DepositHistory(unittest.TestCase):
    def test_seed_join_and_failed_quote(self):
        build_lean_modules("SoraSwap.DepositHistory", "SoraSwap.TwammExample")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=FORMAL, input=PROGRAM, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
