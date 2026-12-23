# SPDX-License-Identifier: Apache-2.0
"""One-based cover table, both lookup directions and swap-with-last closure."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeCoverLive
import SoraSwap.CoverPostedExamples
open SoraSwap
open CoverScan (Table Dense Valid Indexed)
open CodeCoverLive (Cleared)
open CoverPostedExamples (opening unit cfg controls allow issue terms armed breach ready paid)
open CoverExecution.Projection (initial execute applyCall)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
def add := CodeCoverLive.append
def dropId := CodeCoverLive.remove
def fresh := CodeCoverLive.empty
def board := add fresh 1
theorem registered : Dense board ∧ Indexed board issue := by
  obtain ⟨d,h,_⟩ := CodeCoverLive.initialized opening
  have ran : execute cfg controls allow (initial opening) 0 5 (.buy terms) = some issue := rfl
  exact CodeCoverLive.buy d h ran
"""


class CoverLiveTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeCoverLive", "SoraSwap.CoverPostedExamples")

    def test_middle_last_and_single_swap_with_clear(self):
        check_bundle(MODEL + """
def three := add (add (add fresh 7) 24) 10
def two := dropId three 24
def one := dropId two 10
def zero := dropId one 7
def positions (b : Table) := ([0,1,2,3,4].map b.slot, [0,7,24,10,9].map b.index)
#guard positions three == ([0,7,24,10,0], [0,1,2,3,0])
#guard positions two == ([0,7,10,0,0], [0,1,0,2,0])
#guard positions one == ([0,7,0,0,0], [0,1,0,0,0])
#guard positions zero == ([0,0,0,0,0], [0,0,0,0,0]) && zero.count == 0
#guard (CoverScan.Projection.tick (· == 24) 64 1 three).visits == [7,24,10]
def capacity := (List.range 64).foldl (fun b j => add b (j+1)) fresh
def shifted := dropId capacity 1
#guard shifted.count == 63 && shifted.slot 1 == 64 && shifted.index 64 == 1 &&
  shifted.index 1 == 0 && shifted.slot 64 == 0
example : two = CoverScan.Projection.erase three 2 := by
  have a := CodeCoverLive.appendDense (CodeCoverLive.initialized opening).1 (id := 7) rfl
  have b := CodeCoverLive.appendDense a (id := 24) rfl
  have c := CodeCoverLive.appendDense b (id := 10) rfl
  exact CodeCoverLive.removed c (id := 24) (by decide)
example : ¬Dense {two with index := three.index} := by
  intro bad
  exact absurd (bad.forward 2 ⟨by decide,by decide⟩) (by decide)
""", ROOT / "formal")

    def test_observations_and_claim_keep_reverse_lookup_exact(self):
        check_bundle(MODEL + """
theorem stillLive : Indexed board ready := by
  have first : execute cfg controls allow issue 2 6 (.observe 1 ⟨unit,6,0,1⟩) = some armed := rfl
  have next : execute cfg controls allow armed 2 7 (.observe 1 ⟨0,7,0,1⟩) = some breach := rfl
  have last : execute cfg controls allow breach 2 9 (.observe 1 ⟨0,9,0,1⟩) = some ready := rfl
  exact CodeCoverLive.observe (CodeCoverLive.observe (CodeCoverLive.observe registered.2 first) next) last
example : Dense (dropId board 1) ∧ Indexed (dropId board 1) paid := by
  have ran : execute cfg controls allow ready 0 9 (.claim 1 false) = some paid := rfl
  exact CodeCoverLive.claim registered.1 stillLive ran
example : Indexed (dropId board 1) paid := by
  have ran : execute cfg controls allow ready 2 7209 (.claim 1 true) = some paid := rfl
  exact (CodeCoverLive.claim registered.1 stillLive ran).2
#guard (execute cfg controls allow ready 2 7208 (.claim 1 true)).isNone
#guard (execute cfg controls allow paid 0 9000 (.claim 1 false)).isNone
example : ∃ b, Dense b ∧ Indexed b ready ∧ Cleared b :=
  CodeCoverLive.history CoverPostedExamples.lifecycle.1
""", ROOT / "formal")

    def test_expiry_of_second_policy_relocates_third_and_reuses_tail(self):
        check_bundle(MODEL + """
def funded : Ledger.State 3 := {opening with
  supply := fun a => if a = 10 then 13 * unit else 0
  balance := fun a i => if a ≠ 10 then 0 else if i = 0 then 4*unit else if i = 1 then 9*unit else 0}
def sell (s : CoverExecution.State 3) (h : Nat) := applyCall cfg controls allow s 0 h (.buy terms)
def a := sell (initial funded) 5
def b := sell a 5
def c := sell b 5
def e := applyCall cfg controls allow c 2 19 (.expire 2)
def f := sell e 20
def old := add (add board 2) 3
def current := dropId old 2
#guard (execute cfg controls allow c 2 18 (.expire 2)).isNone
#guard e.live == 2 && e.reserved == 8*unit && e.book.length == 3
#guard (execute cfg controls allow e 2 20 (.expire 2)).isNone
#guard f.live == 3 && f.book.length == 4 && f.reserved == 12*unit
#guard [0,1,2,3,4].map (add current 4).slot == [0,1,3,4,0]
#guard [0,1,2,3,4].map (add current 4).index == [0,1,0,2,3]
example : Indexed (add current 4) f ∧ Cleared current := by
  obtain ⟨d,h,clean⟩ := CodeCoverLive.initialized funded
  have first : execute cfg controls allow (initial funded) 0 5 (.buy terms) = some a := rfl
  have next : execute cfg controls allow a 0 5 (.buy terms) = some b := rfl
  have last : execute cfg controls allow b 0 5 (.buy terms) = some c := rfl
  have expiry : execute cfg controls allow c 2 19 (.expire 2) = some e := rfl
  have another : execute cfg controls allow e 0 20 (.buy terms) = some f := rfl
  obtain ⟨d₁,h₁⟩ := CodeCoverLive.preserved d h first
  obtain ⟨d₂,h₂⟩ := CodeCoverLive.preserved d₁ h₁ next
  obtain ⟨d₃,h₃⟩ := CodeCoverLive.preserved d₂ h₂ last
  obtain ⟨d₄,h₄⟩ := CodeCoverLive.expire d₃ h₃ expiry
  have clear : Cleared old := CodeCoverLive.appendCleared
    (CodeCoverLive.appendCleared (CodeCoverLive.appendCleared clean 1) 2) 3
  exact ⟨(CodeCoverLive.buy d₄ h₄ another).2,CodeCoverLive.cleared d₃ h₃ clear expiry⟩
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
