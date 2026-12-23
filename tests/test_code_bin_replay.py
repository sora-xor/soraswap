# SPDX-License-Identifier: Apache-2.0
"""Kernel regressions for replayed bin offers, effective ticks and router child requests."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeBinExample
import SoraSwap.CodeBinRouter
open SoraSwap
open CodeBinExample (host pool step valid matching prices observe casesChecked)
open CodeBinReplay (Matching simulate run permitted planned)
open CodeBinPrivacy (visible)
open CodeBinRouter (answer)
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option Elab.async false

variable {f g : CodeImage.File}

def venue (p : SwapExecution.Pool) : SwapIntent.Venue 3 :=
  ⟨p,fun base => if base then 10 else 11,by decide,1,2⟩
"""

REVERSE = """
-- Quote input at ten ticks per lot, base output at a hundred ticks per lot.
def reversePool : SwapExecution.Pool := {pool with
  cfg := ⟨false,some 26,some 27,5,0,0,10000,by decide⟩
  read := fun k =>
    if k = 0 then ⟨10^28,by decide,205,10⟩
    else if k = 1 then ⟨11 * 10^27,by decide,1005,20⟩
    else ⟨121 * 10^26,by decide,1005,30⟩}

def scaled : CodeBinEval.Host :=
  {host with definition := fun k => if k = 14 then some (some 26) else some (some 27)}

theorem reverseMatch : Matching scaled reversePool step := by
  refine ⟨⟨rfl,rfl⟩,?_,valid⟩
  intro k hk
  simp [reversePool,pool] at hk
  rcases hk with rfl | rfl | rfl <;> decide +kernel
"""

PRIVACY = """
-- Change IDs and unrelated reads, explicitness of scale 28, scratch and child answers.
def alternate : CodeBinEval.Host :=
  ⟨fun k => k + 1000,fun _ => some (some 28),fun i j => i+j+17,fun _ _ _ _ => some 777⟩
theorem same : visible host = visible alternate := by decide +kernel
def missing : CodeBinEval.Host :=
  {alternate with definition := fun k => if k = 1014 then none else some (some 28)}
"""


class BinReplayTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeBinExample", "SoraSwap.CodeBinRouter")

    def test_cap_equality_dust_and_empty_reserve(self):
        check_bundle(MODEL + """
-- 101 gross and 100 gross both pay 99. Equality spends just 100.
example : SwapArithmetic.Projection.output pool.cfg (pool.read 0) 101 =
    RouteBinQuote.payable pool.cfg (pool.read 0) := by decide +kernel
example (ok : CodeBinBundle.Checked f) :
    CodeBinOffer.read f host pool step 0 101 = some (100,99) ∧
    CodeBinOffer.read f host pool step 1 1 = some (1,0) := by
  constructor
  · rw [CodeBinOffer.recover ok matching.scales matching.prices (by decide) (by decide) (by decide)]
    decide +kernel
  · rw [CodeBinOffer.recover ok matching.scales matching.prices (by decide) (by decide) (by decide)]
    decide +kernel

-- The dust visit neither charges a fee nor overwrites the second bin.
example (ok : CodeBinBundle.Checked f) :
    (simulate f host pool step 101).map observe =
      some ([0,1],1,99,1,99,[(0,199,10,1)]) ∧
    (simulate f host pool step 1).map observe = some ([0],1,0,0,0,[]) := by
  rw [planned ok matching (by decide) (by decide), planned ok matching (by decide) (by decide)]
  constructor <;> rfl
example (ok : CodeBinBundle.Checked f) :
    run f host pool step 101 99 false = some (100,99) ∧
    run f host pool step 101 99 true = none ∧ run f host pool step 1 0 false = none ∧
    run f host pool step 0 0 false = none := by
  simp only [permitted ok matching]
  decide +kernel

example (ok : CodeBinBundle.Checked f) :
    ∃ t, CodeBinReplay.Confirmed f host pool step 101 99 100 99 false t := by
  apply CodeBinReplay.confirmed ok matching
  rw [permitted ok matching]
  decide +kernel

-- With no spendable output in the first bin the full input reaches the next.
def dry := {pool with cfg := {pool.cfg with minQuote := 109}}
example (ok : CodeBinBundle.Checked f) :
    (simulate f host dry step 100).map observe = some ([0,1],0,99,1,89,[(1,179,311,1)]) := by
  have matchDry : Matching host dry step := ⟨⟨rfl,rfl⟩,prices,valid⟩
  rw [planned ok matchDry (by decide) (by decide)]
  rfl
""", ROOT / "formal")

    def test_scaled_quote_input_and_child(self):
        check_bundle(MODEL + REVERSE + """
example (ok : CodeBinBundle.Checked f) :
    (simulate f scaled reversePool step 550).map observe =
      some ([0,1],0,543,7,500,[(0,5,217,3),(1,705,356,4)]) := by
  rw [planned ok reverseMatch (by decide) (by decide)]
  rfl
example (ok : CodeBinBundle.Checked f) :
    run f scaled reversePool step 550 500 true = some (550,500) ∧
    run f scaled reversePool step 550 501 true = none ∧
    run f scaled reversePool step 551 0 false = none := by
  simp only [permitted ok reverseMatch]
  decide +kernel

example (ok : CodeBinBundle.Checked f) :
    CodeRoutePool.Child (venue reversePool) 17 (answer f scaled (venue reversePool) step 17) :=
  CodeBinRouter.child ok reverseMatch

example (ok : CodeBinBundle.Checked f) :
    let child := answer f scaled (venue reversePool) step 17
    child 1704 52 17 [550,500] = some 500 ∧ child 1252 46 17 [550,0,500,1] = some 500 ∧
    child 1704 52 17 [550,501] = none ∧ child 1597 50 17 [550,0] = none := by
  simp only [answer,CodeBinRouter.dispatch,venue,permitted ok reverseMatch]
  decide +kernel
""", ROOT / "formal")

    def test_effective_scale_and_unrelated_host_state(self):
        check_bundle(MODEL + PRIVACY + """
example : visible host ≠ visible missing ∧ host.field 14 ≠ alternate.field 14 ∧
    host.scratch 1 2 ≠ alternate.scratch 1 2 ∧ host.answer 0 0 0 [] ≠ alternate.answer 0 0 0 [] ∧
    host.definition (host.field 14) ≠ alternate.definition (alternate.field 14) := by decide +kernel

example (left : CodeBinBundle.Checked f) (right : CodeBinBundle.Checked g) :
    (simulate g alternate pool step 300).map observe =
      some ([0,1],0,297,3,278,[(0,199,10,1),(1,278,221,2)]) := by
  rw [CodeBinPrivacy.replay right left same.symm]
  exact CodeBinExample.trace left

example (left : CodeBinBundle.Checked f) (right : CodeBinBundle.Checked g) :
    run g alternate pool step 300 278 true = some (300,278) ∧
    run g alternate pool step 300 279 true = none ∧
    run g alternate CodeBinExample.limited step 300 215 true = none ∧
    run g alternate CodeBinExample.strict step 300 99 false = some (100,99) := by
  obtain ⟨a,b,_,c,d,_⟩ := casesChecked left
  simp only [CodeBinPrivacy.identical right left same.symm]
  exact ⟨a,b,c,d⟩

example (left : CodeBinBundle.Checked f) (right : CodeBinBundle.Checked g)
    (auth : Ledger.Admit 3) (l : Ledger.State 3) (s : CodeRouteRecord.Store)
    (u : CodeQuoteEval.Inputs) (m : CodeRouteTable.Method) (x : Int) (minOut : Nat) :
    CodeRouteLedger.commit auth l s (CodeRouteLedger.prepare f (venue pool) u
      (answer f host (venue pool) step 17) s 74 1 m 300 x minOut) =
    CodeRouteLedger.commit auth l s (CodeRouteLedger.prepare f (venue pool) u
      (answer g alternate (venue pool) step 17) s 74 1 m 300 x minOut) :=
  CodeBinRouter.privateCommit left right same auth l

def request := CodeBinOffer.args pool.cfg (pool.read 0) 0 step 300
example (ok : CodeBinBundle.Checked f) :
    CodeBinImage.run f host request = some 99 ∧ CodeBinImage.run f missing request = none := by
  simp only [CodeBinImage.refines ok]
  decide +kernel
""", ROOT / "formal")

    def test_child_rejects_mismatched_envelopes(self):
        check_bundle(MODEL + """
example (ok : CodeBinBundle.Checked f) :
    let child := answer f host (venue pool) step 17
    child 1252 46 17 [300,1,278,1] = some 278 ∧ child 1597 50 17 [300,278] = some 278 ∧
    child 1704 52 17 [300,278] = none ∧ child 1597 50 18 [300,278] = none ∧
    child 1597 52 17 [300,278] = none ∧ child 1597 50 17 [300,278,1] = none ∧
    child 1252 46 17 [300,0,278,1] = none ∧ child 1252 46 17 [300,1,278,0] = none ∧
    child 1252 46 17 [300,1,278] = none ∧ child 1252 46 17 [300,1,279,1] = none := by
  simp only [answer,CodeBinRouter.dispatch,venue,permitted ok matching]
  decide +kernel
""", ROOT / "formal")
