/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SwapExecution
import SoraSwap.CodeBinReplay

/-!
Three live bins for sales of the base asset. Directed IDs 0, 1 and 2
represent physical bins 0, -1 and -2. Prices and quantities count
10⁻²⁸ units. The second payout shows why the cached reciprocal matters.
Multiplying 198 by the rounded reciprocal of 1.1 pays only 179 ticks.
-/
namespace SoraSwap.CodeBinExample
open SwapExecution
open SwapArithmetic (Snapshot)
open SwapArithmetic.Projection (offer output inputTick outputTick)

def step : Int := 100_000

def read (k : Int) : Snapshot :=
  if k = 0 then ⟨BinPrice.scale, by decide, 100, 109⟩
  else if k = 1 then ⟨9090909090909090909090909090, by decide, 80, 400⟩
  else ⟨8264462809917355371900826446, by decide, 80, 400⟩

def next (k : Int) :=
  if k = BinIndex.first then 0
  else if k = 0 then 1 else if k = 1 then 2 else BinIndex.last

def pool : Pool where
  cfg := ⟨true,none,none,0,10,0,10_000,by decide⟩
  read := read
  ids := [0,1,2]
  active := 0
  step := next
  initial := BinPrice.scale
  positive := by decide
  impactCap := 2000
  limit := 3
  bounds := by decide

theorem valid : BinIndex.Valid pool.ids pool.active pool.step := by
  refine ⟨by decide, by decide, ?_, by unfold BinIndex.InRange; decide, ?_⟩
  · intro k hk
    simp [pool] at hk
    rcases hk with rfl | rfl | rfl <;> unfold BinIndex.InRange <;> decide
  · intro k hk
    simp [pool] at hk
    rcases hk with rfl | (rfl | rfl | rfl) | rfl <;>
      simp [pool, BinIndex.Link, next, BinIndex.first, BinIndex.last]

theorem prices : ∀ k ∈ pool.ids,
    BinPrice.price (BinCache.orient pool.cfg.baseInput k) step = some (pool.read k).price := by
  intro k hk
  simp [pool] at hk
  rcases hk with rfl | rfl | rfl <;> decide +kernel

theorem amounts :
    inputTick pool.cfg = 1 ∧ outputTick pool.cfg = 1 ∧
    BinIndex.candidates pool.ids pool.active pool.step = [0,1,2] ∧
    keys pool 300 = [0,1] ∧ output pool.cfg (pool.read 0) 300 = 297 ∧
    offer pool.cfg (pool.read 0) 300 = (100,99) ∧
    offer pool.cfg (pool.read 1) (300 - 100) = (200,179) := by decide +kernel

theorem full : execute pool 300 278 true = some (300,278) := by decide +kernel

theorem report : Report pool 300 278 300 278 true := by
  exact execution valid full

theorem balances :
    (posted pool 300).map (fun w => (w.key,w.base,w.quoteReserve,w.fee)) =
      [(0,199,10,1),(1,278,221,2)] ∧
    deposits pool 300 = 297 ∧ fees pool 300 = 3 ∧ withdrawals pool 300 = 278 ∧
    execute pool 300 279 true = none := by decide +kernel

def limited := { pool with cfg := { pool.cfg with liquidityCap := 210 } }

/-- The second bin still has output liquidity. Reaching its input limit
    ends the scan even though the third bin is live and allowed. -/
theorem stopBelowCapacity :
    limited.allowed 2 = true ∧ offer limited.cfg (limited.read 0) 300 = (100,99) ∧
    offer limited.cfg (limited.read 1) 200 = (130,116) ∧ keys limited 300 = [0,1] ∧
    execute limited 300 215 false = some (230,215) ∧ execute limited 300 215 true = none := by
  decide +kernel

def strict := { pool with impactCap := 909 }

theorem impactStop :
    impact strict.start (strict.read 1).price = 910 ∧ strict.allowed 1 = false ∧
    keys strict 300 = [0] ∧ execute strict 300 99 false = some (100,99) ∧
    execute strict 300 99 true = none := by decide +kernel

theorem partialReports :
    Report limited 300 215 230 215 false ∧ Report strict 300 99 100 99 false := by
  exact ⟨execution valid stopBelowCapacity.2.2.2.2.1, execution valid impactStop.2.2.2.1⟩

def host : CodeBinEval.Host := ⟨id,fun _ => some none,fun _ _ => 0,fun _ _ _ _ => none⟩

theorem matching : CodeBinReplay.Matching host pool step :=
  ⟨⟨rfl,rfl⟩,prices,valid⟩

def observe (t : CodeBinWalk.Trace) :=
  (t.visits,t.plan.remaining,t.plan.reserves,t.plan.fees,t.plan.output,
    t.changes.map fun w => (w.key,w.base,w.quoteReserve,w.fee))

variable {f : CodeImage.File}

theorem trace (image : CodeBinBundle.Checked f) :
    (CodeBinReplay.simulate f host pool step 300).map observe =
      some ([0,1],0,297,3,278,[(0,199,10,1),(1,278,221,2)]) := by
  rw [CodeBinReplay.planned image matching (by decide) (by decide)]
  rfl

theorem casesChecked (image : CodeBinBundle.Checked f) :
    CodeBinReplay.run f host pool step 300 278 true = some (300,278) ∧
    CodeBinReplay.run f host pool step 300 279 true = none ∧
    CodeBinReplay.run f host limited step 300 215 false = some (230,215) ∧
    CodeBinReplay.run f host limited step 300 215 true = none ∧
    CodeBinReplay.run f host strict step 300 99 false = some (100,99) ∧
    CodeBinReplay.run f host strict step 300 99 true = none := by
  have cap : CodeBinReplay.Matching host limited step := ⟨⟨rfl,rfl⟩,prices,valid⟩
  have bound : CodeBinReplay.Matching host strict step := ⟨⟨rfl,rfl⟩,prices,valid⟩
  simp only [CodeBinReplay.permitted image matching,CodeBinReplay.permitted image cap,
    CodeBinReplay.permitted image bound]
  exact ⟨full, balances.2.2.2.2, stopBelowCapacity.2.2.2.2.1, stopBelowCapacity.2.2.2.2.2,
    impactStop.2.2.2.1, impactStop.2.2.2.2⟩

end SoraSwap.CodeBinExample
