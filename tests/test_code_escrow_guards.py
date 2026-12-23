# SPDX-License-Identifier: Apache-2.0
"""Escrow host observations, path selection and replay on the compiled words."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_escrow_image import _escrow, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeEscrowGuards
open SoraSwap
open CodeEscrowMachine (Cell Event Host Path Gap Exit answer invoke)
open CodeEscrowBlocks (load)
open CodeEscrowSpec (spec key paths)
open CodeEscrowSelect (Frame select)
open CodeEscrowGuards (reply)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def entry (expiry : Nat := 12) (q : Nat := 7) (maker : Fin 4 := 0) (taker : Fin 4 := 2) :
    Escrow.Row 4 := ⟨⟨maker,10,q,expiry,.escrow taker 42⟩,11,none⟩
def closed := {entry 12 with result := some ⟨0,11,.cancelled⟩}
def fresh : Frame 4 := ⟨.create,0,1,12,4,none,none,2,10,7,12,42,none⟩
def direct := {fresh with method := .accept,caller := 2,row := some (entry 12)}
def triggered :=
  {direct with method := .trigger,caller := 3,eventId := some 4,eventCode := some 42,code := -1}
def cancel := {direct with method := .cancel,caller := 0}
def refund := {direct with method := .refund,slot := 13}
def change (h : Host) (event : Event) (x : Option Bool) : Host :=
  fun e => if e = event then x else h e
def fits (h : Host) (p : Path) := (spec p).log.all fun e => answer p e == h e
def candidates (f : Frame 4) (h : Host) :=
  paths.filter fun p => p.action == f.method && fits h p
def makerKey := Event.lookup (key 26)
def lookupCode := Event.lookup (key 11 .eventId)
def directCheck := Event.test 0x1010a (.field 11) .code
def eventCheck := Event.test 0x1010a (.field 11) .eventCode
def callerCheck := Event.test 0x5f .authority (.field 14)
def live := Event.test 0x1010d .slot (.field 12)
def positive := Event.test 0x1014e .qty (.lit 25)
"""

FRAMES = """
-- A typed book contains a whole record or no record. Partial records
-- are exercised separately by withholding individual field replies.
def whole : Path → Bool
  | .gap _ .maker => true
  | .gap .. => false
  | _ => true
def takes (f : Frame 4) : List (Frame 4) :=
  [{f with row := some closed},{f with code := 0,eventCode := some 0},{f with slot := 13}] ++
  [0,12].flatMap fun deadline =>
    [{f with row := some (entry deadline 0)},
     {f with custody := 2,row := some (entry deadline)},{f with row := some (entry deadline)}]
def frames : List (Frame 4) :=
  [{fresh with row := some closed},{fresh with qty := 0},{fresh with expiry := -1},
   {fresh with expiry := 0,code := -1},{fresh with expiry := 0,caller := 1},
   {fresh with expiry := 0},{fresh with code := 0},{fresh with caller := 1},fresh,
   {triggered with eventId := none},{triggered with eventCode := none},
   {direct with row := none},{triggered with row := none},{cancel with row := none},
   {refund with row := none},{direct with caller := 3,row := some (entry 0)},
   {direct with caller := 3}] ++
  takes direct ++ takes triggered ++
  [{cancel with caller := 2},{cancel with row := some closed},
   {cancel with row := some (entry 12 0)},{cancel with custody := 0},cancel,
   {refund with row := some closed},{refund with row := some (entry 0)},
   {refund with slot := 12},{refund with row := some (entry 12 0)},{refund with custody := 0},refund,
   {fresh with method := .main},{fresh with method := .config},
   {fresh with method := .state},{direct with method := .state}]
"""


def _image():
    return MODEL + f"def image : CodeImage.File := {_escrow(_table(), _words())}\n" + """
def run (f : Frame 4) (h : Host) := invoke (load image) f.method h
"""


class EscrowGuardsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeEscrowGuards")

    def test_frame_comparisons_before_and_after_expiry(self):
        check_bundle(MODEL + """
example : reply fresh makerKey = some false ∧ reply direct makerKey = some true ∧
    reply fresh positive = some true ∧ reply {fresh with qty := 0} positive = some false ∧
    reply direct lookupCode = some false ∧ reply triggered lookupCode = some true ∧
    reply triggered (.lookup (.key 11 (.encoded 8 .eventId))) = none := by decide +kernel
example : reply direct directCheck = some true ∧ reply direct eventCheck = none ∧
    reply triggered directCheck = some false ∧ reply triggered eventCheck = some true ∧
    reply direct callerCheck = some true ∧ reply triggered callerCheck = some false ∧
    reply triggered (.event 32) = some true ∧ reply direct (.event 33) = some false ∧
    reply triggered (.event 31) = none := by decide +kernel
example : reply direct live = some true ∧ reply refund live = some false ∧
    reply direct (.test 0x1010e .slot (.field 12)) = some false ∧
    reply refund (.test 0x1010e .slot (.field 12)) = some true ∧
    reply fresh (.test 0x1010f .expiry .slot) = some true ∧
    reply {fresh with expiry := -1} (.test 0x1010f .expiry .slot) = some false ∧
    reply direct (.test 0x5f .authority .qty) = none ∧
    reply direct (.test 0xffff .code .expiry) = none := by decide +kernel
""", ROOT / "formal")

    def test_typed_frames_reach_every_complete_record_path(self):
        check_bundle(_image() + FRAMES + """
#guard frames.length == 50 && frames.map select == paths.filter whole
#guard frames.all fun f =>
  candidates f (reply f) == [select f] && run f (reply f) == some (spec (select f))
-- Missing responses to any observed query stop the interpreter. Publications,
-- provisional writes and payments are events requiring no host decision.
#guard frames.all fun f => (spec (select f)).log.all fun e => match e with
  | .lookup .. | .event .. | .test .. =>
    (reply f e).isSome && (run f (change (reply f) e none)).isNone
  | _ => (reply f e).isNone
""", ROOT / "formal")

    def test_withholding_one_field_aborts_before_writes(self):
        check_bundle(_image() + FRAMES + """
def exits : List (Exit × Frame 4) :=
  [(.accept,direct),(.trigger,triggered),(.cancel,cancel),(.refund,refund)]
def gaps : List Gap := [.taker,.asset,.amount,.expiry,.code,.status]
def partials := exits.flatMap fun x => gaps.map fun gap => Path.gap x.1 gap
#guard partials == paths.filter (fun p => !whole p)
#guard exits.all fun (exit,f) => gaps.all fun gap =>
  let subject := if exit == .trigger then Cell.eventId else .id
  let h := change (reply f) (.lookup (key gap.index subject)) (some false)
  let p := Path.gap exit gap
  candidates f h == [p] && run f h == some (spec p) && (spec p).final == .aborted 10 2 &&
  ((spec p).log.all fun e => match e with | .payment .. | .write .. => false | _ => true)
""", ROOT / "formal")

    def test_observed_replies_change_the_control_path(self):
        check_bundle(_image() + """
def altered (f : Frame 4) (v : Event) (value : Bool) (path : Path) :=
  let h := change (reply f) v (some value)
  let usual := spec (select f)
  usual.log.contains v && !fits h (select f) && candidates f h == [path] &&
    spec path != usual && run f h == some (spec path)
#guard altered fresh positive false (.create .zero)
#guard altered fresh makerKey true (.create .duplicate)
#guard altered direct directCheck false (.take false .mismatch)
#guard altered direct callerCheck false (.wrong true)
#guard altered direct live false (.take false .expired)
#guard altered triggered (.event 32) false (.invalid false)
#guard altered triggered (.event 33) false (.invalid true)
#guard altered triggered eventCheck false (.take true .mismatch)
#guard altered triggered lookupCode false (.gap .trigger .code)
#guard altered refund (.test 0x1010e .slot (.field 12)) false (.refund .live)
#guard altered cancel (.test 0x5f .authority (.field 26)) false (.cancel .wrong)
-- With no answer, the call cannot be evaluated at all.
#guard candidates triggered (change (reply triggered) (.event 33) none) == []
""", ROOT / "formal")

    def test_replay_ignores_unobserved_queries(self):
        check_bundle(_image() + """
def perturb (f : Frame 4) (v : Event) (value : Option Bool) :=
  let h := change (reply f) v value
  !(spec (select f)).log.contains v && h v != reply f v &&
    run f h == some (spec (select f)) && candidates f h == [select f]
#guard perturb direct (.event 32) (some true)
#guard perturb direct eventCheck (some false)
#guard perturb triggered callerCheck (some true)
#guard perturb triggered directCheck (some true)
#guard perturb triggered makerKey (some false)
#guard perturb {triggered with eventId := none} (.event 33) none
#guard perturb {direct with code := 0} callerCheck none
#guard perturb {fresh with qty := 0} (.lookup (.lit 22)) none
example {x} (ok : CodeEscrowImage.Checked x) (f : Frame 4) (noise : Host) :
    let log := (spec (select f)).log
    let mixed : Host := fun e => if e ∈ log then reply f e else noise e
    invoke (load x.file) f.method mixed = some (spec (select f)) := by
  intro log mixed
  apply (CodeEscrowReplay.replay (k := mixed) (CodeEscrowGuards.actual ok f)).2
  intro e seen
  simp [mixed,log,seen]
example {x} (ok : CodeEscrowImage.Checked x) (f : Frame 4) (h : Host)
    (different : invoke (load x.file) f.method h ≠ some (spec (select f))) :
    ∃ e ∈ (spec (select f)).log, reply f e ≠ h e := by
  apply Classical.byContradiction
  intro absent
  apply different
  apply (CodeEscrowReplay.replay (k := h) (CodeEscrowGuards.actual ok f)).2
  intro e seen
  exact Classical.byContradiction (fun mismatch => absent ⟨e,seen,mismatch⟩)
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
