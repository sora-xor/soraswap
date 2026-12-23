# SPDX-License-Identifier: Apache-2.0
"""Typed margin writes and reads of preceding staged updates."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_margin_image import ARTIFACT, _margin, _retained, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeMarginStorage
import SoraSwap.CodeMarginGuards
open SoraSwap CodeMarginStorage
open CodeMarginMachine (Cell invoke)
open CodeMarginBlocks (Action load)
open CodeMarginDecode (changes parse writes pair)
open CodeMarginSpec (key value score owed)
open CodeMarginSelect (Frame)
open Markets.Margin (S)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def frame (method : Action) (col exp : Nat) : Frame 3 :=
  ⟨method,0,⟨0,1,10,10000*S,10000*S,100⟩,true,
    some ⟨0,col,exp,600,Markets.Margin.health col exp (10000*S),7⟩,
    true,100,(10000*S : Nat),(8500*S : Nat),(1200*S : Nat),false,500*S,true,true,true⟩
def action (method : Action) := frame method 400 200
def fresh := {action .deposit with row := none,stored := false}
def listed := {action .register with listed := false,row := none,stored := false}
def shifted (f : Frame 3) := {f with market := {f.market with weight := 10000*S-1}}
def low := frame .liquidate 100 101
def zero := frame .liquidate 0 1
def capped := frame .liquidate 100 200
def existing := {frame .approve 100 0 with row := some ⟨0,100,0,0,10000*S,0⟩,qty := 0,stored := false}

def replay (file : CodeImage.File) (f : Frame 3) :=
  match invoke (load file) f.method (CodeMarginGuards.reply f) with
  | none => false
  | some r =>
    match parse r with
    | none => false
    | some raw => (CodeMarginExecution.resolve f raw).any fun (p : CodeMarginExecution.Proposal 3) =>
        writes r.log == changes raw.edit && store f (writes r.log) == some (after f raw.edit p.change)
"""
CHECKS = """
def edits := [listed,action .configure,fresh,action .deposit,action .withdraw,{action .approve with qty := 300},
  action .lock,action .release,existing,frame .release 300 100,frame .withdraw 300 0,
  shifted (action .deposit),shifted (action .withdraw),shifted (action .lock),shifted (action .release)]
#guard edits.all (replay file)
#guard [zero,low,capped].all fun f =>
  [true,false].all fun explicit => [true,false].all fun configured =>
    replay file {f with
      explicit,configured,market := {f.market with tick := if explicit then 100 else 1},rate := if configured then 0 else 500*S}
#guard [frame .withdraw 200 200,{fresh with actor := 1},action .health,action .market].all fun f =>
  (invoke (load file) f.method (CodeMarginGuards.reply f)).any fun r => (parse r).isNone
"""


class MarginStorageTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeMarginStorage", "SoraSwap.CodeMarginGuards")

    def test_execute_and_replay_typed_writes(self):
        check_bundle(MODEL + f"def file : CodeImage.File := {_margin(_table(), _words())}\n" + CHECKS,
                     ROOT / "formal")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained PortfolioMargin image")
    def test_retained_ordered_updates(self):
        check_bundle(MODEL + f"def file : CodeImage.File := {_retained()}\n" + CHECKS, ROOT / "formal")

    def test_staged_health_and_initialization(self):
        check_bundle(MODEL + """
#guard (store fresh (changes (.deposit true .zero))).any fun s =>
  s.position.owner == some 0 && s.position.linked == some true &&
  s.position.collateral == some 100 && s.position.exposure == some 0 &&
  s.position.health == some (10000*S) && s.position.approval == none
#guard (store fresh (changes (.deposit false .zero))).isNone
#guard (store fresh (changes (.deposit true .zero)).reverse).isNone
#guard (store existing (changes .approve)).any fun s =>
  (snapshot existing).position.approval.isNone && s.position.approval == some 0
def latest := action .lock
def lockEdits := changes (.lock .normal)
#guard (store latest lockEdits).any fun s =>
  s.position.exposure == some 300 && s.position.health == some (400*10000*S/300)
#guard (store latest lockEdits.reverse).any fun s =>
  s.position.exposure == some 300 && s.position.health == some (400*10000*S/200)
#guard (store latest (changes (.lock .shifted))).isNone
#guard (store (shifted latest) lockEdits).isNone
#guard (store (frame .release 200 50) (changes (.release .zero))).isNone
#guard (store (frame .withdraw 50 0) (changes (.withdraw .zero))).isNone
#guard (store latest [pair 6 7 (score false) .market]).isNone
#guard (store latest [pair 6 4 (score false)]).isNone
#guard (store latest [pair 5 4 (.addQ (value 3) .qty)]).isNone
""", ROOT / "formal")

    def test_caps_defaults_and_wrong_cells(self):
        check_bundle(MODEL + """
def debit (f : Frame 3) (v : Cell) := quantity f (snapshot f) v
#guard debit low (owed true false) == some 100
#guard debit low (owed false false) == none
#guard debit low (owed true true) == none
#guard debit capped (owed true false) == some 200
#guard (store capped (changes (.liquidate (owed true false)))).isNone
#guard (store capped (changes (.liquidate (value 3)))).any fun s =>
  s.position.exposure == some 0 && s.position.collateral == some 0 &&
  s.position.health == some (10000*S) && s.position.liquidations == some 8
#guard (store zero (changes (.liquidate (owed true false)))).any fun s =>
  s.position.exposure == some 0 && s.position.liquidations == some 8
#guard (store {listed with risk := -1} (changes .register)).isNone
#guard (store {action .configure with penalty := -1} (changes .configure)).isNone
example {f : Frame 3} {p : CodeMarginExecution.Proposal 3} (ok : Canonical f)
    (hit : CodeMarginExecution.dry f = some p) :
    let result := CodeMarginSpec.spec (CodeMarginSelect.select f)
    ∃ raw, parse result = some raw ∧ writes result.log = changes raw.edit ∧
      store f (writes result.log) = some (after f raw.edit p.change) := by
  obtain ⟨raw,parsed,_,final⟩ := prepared ok hit
  exact ⟨raw,parsed,ordered parsed,final⟩
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
