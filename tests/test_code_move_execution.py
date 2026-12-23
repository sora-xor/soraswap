# SPDX-License-Identifier: Apache-2.0
"""Run the transfer programs, decode observed packets and post a synthetic batch."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_binding import _frame, _pointer
from test_code_move_image import QUANTITY, _file, _words
from test_code_move_ledger import BOOK, MODEL as LEDGER
from test_code_route_record import _call
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = "import SoraSwap.CodeMoveHistory\n" + LEDGER + """
open CodeMoveMachine (execute Packet)
open CodeMoveBlocks (words trap)
open CodeMoveDecode (decode effects payment)
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

def yes : Flags := ⟨true,true,true,true,true,true⟩
def actual (k : Kind) (b : Flags) :=
  execute (words k) (if k = .seed then [] else trap) k b
def pool := call .pool 0 1 8
def transfer : Packet := ⟨4820,.src,.dst,.token,.quantity,.raw 0⟩
"""


class MoveExecutionTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeMoveHistory")

    def test_observed_events_and_failure_paths(self):
        check_bundle(MODEL + """
example : kinds.map (fun k => (actual k yes).map fun r =>
      (r.log.filterMap payment).map Packet.pc) =
    [2599,3263,2055,4820,1828,1290,1656,1768,508,7753,2182,1363,5337,9220,1703].map
      (fun pc => some [pc]) := by decide +kernel
example : actual .pool yes = some ⟨.returned,[.publish .src,.publish .dst,.publish .src,
    .publish .dst,.publish .token,.publish .quantity,.publish (.raw 0),.transfer transfer]⟩ ∧
    actual .pool {yes with positive := false} = some ⟨.returned,[]⟩ ∧
    actual .pool {yes with different := false} =
      some ⟨.aborted 7 44,[.publish .src,.publish .dst,.publish (.lit 7)]⟩ ∧
    actual .seed {yes with different := false} =
      some ⟨.returned,[.publish .src,.publish .dst]⟩ := by decide +kernel
example : actual .margin {yes with asset := false} =
      some ⟨.aborted 17 15,[.lookup 33,.publish (.lit 17)]⟩ ∧
    actual .margin {yes with vault := false} =
      some ⟨.aborted 17 15,[.lookup 33,.lookup 23,.publish (.lit 17)]⟩ ∧
    actual .margin {yes with fetched := false} =
      some ⟨.aborted 17 15,[.lookup 33,.lookup 23,.lookup 33,.allocate,.publish (.lit 17)]⟩ ∧
    actual .perps {yes with converted := false} = some ⟨.aborted 16 1627965731,
      [.publish .src,.publish .dst,.publish .whole,.convert,.allocate,.publish (.lit 16)]⟩ :=
  by decide +kernel
example : CodeMoveTrace.path .options yes ∧ CodeMoveTrace.path .cover {yes with positive := false}
    := by decide +kernel
""", ROOT / "formal")

    def test_mutations_reach_execution(self):
        check_bundle(MODEL + """
def changed (i w : Nat) := execute ((words .pool).set i w) trap .pool yes
def denied := {yes with different := false}
-- Change the source register after the account comparison. The packet and
-- the decoded debit now use the destination, regardless of the call inputs.
example : (changed 34 0x200a1700).bind (effects host pool) =
    some [⟨11,.transfer 1 1 8⟩] := rfl
example : (changed 54 0x20000000).bind (effects host pool) = some [] := rfl
example : changed 15 0x340b0036 = none ∧ changed 54 0xffffffff = none ∧
    changed 67 0x201f1f40 = none ∧ changed 18 0x46000000 = actual .pool yes ∧
    execute (words .pool) [] .pool denied = none ∧
    execute (words .pool) (trap.set 1 0x200c0001) .pool denied = none ∧
    execute ((words .pool).set 31 0x340a0006) trap .pool denied =
      some ⟨.aborted 6 44,[.publish .src,.publish .dst,.publish (.lit 6)]⟩ := by decide +kernel
-- The changed branch above is dead on a positive amount, but loops on zero.
example : execute ((words .pool).set 18 0x46000000) trap .pool {yes with positive := false}
    = none := by decide +kernel
""", ROOT / "formal")

    def test_decoded_operands_and_malformed_packets(self):
        check_bundle(MODEL + """
def paid (c : Call 4) := (actual c.kind (flags host c)).bind (effects host c)
example : paid (call .cover 0 1 8) = some [⟨13,.transfer 0 1 8⟩] := rfl
example : paid (call .margin 1 2 9) = some [⟨7,.transfer 1 2 9⟩] := rfl
example : paid (call .perps 1 2 4) = some [⟨11,.transfer 1 2 (4 * 10^28)⟩] := rfl
example : paid (call .perps 1 2 6) = none := rfl
example : decode host pool {transfer with pc := 4819} = none := rfl
example : decode host pool {transfer with scope := .raw 1} = none := rfl
example : decode host pool {transfer with destination := .market} = none := rfl
example : decode host pool {transfer with amount := .whole} = none := rfl
example : decode host pool {transfer with asset := .missing} = none := rfl
example : effects host pool ⟨.returned,[.transfer transfer,.transfer transfer]⟩ = none := rfl
example : effects host pool ⟨.aborted 7 44,[.transfer transfer]⟩ = none := rfl
""", ROOT / "formal")

    def test_receipt_disclosures(self):
        check_bundle(MODEL + """
open CodeMoveReceipt (read)
def receipt (c : Call 4) := (actual c.kind (flags host c)).bind (read host c)
example : receipt (call .seed 1 1 99) = some ⟨.seed,.returned,[.account 1,.account 1]⟩ ∧
    receipt (call .pool 0 1 0) = some ⟨.pool,.returned,[]⟩ ∧
    receipt (call .perps 0 1 6) = some ⟨.perps,.aborted 16 1627965731,
      [.account 0,.account 1,.whole 6,.convert,.allocate,.table 16]⟩ ∧
    receipt (call .margin 1 2 9) = some ⟨.margin,.returned,
      [.lookup 33 (some "spot"),.lookup 23 (some "spot"),.lookup 33 (some "spot"),.allocate,
       .account 1,.account 2,.asset 7,.quantity 9,.scope 0,.write ⟨7,.transfer 1 2 9⟩]⟩ ∧
    receipt (call .cover 1 2 4) = some ⟨.cover,.returned,
      [.account 1,.account 2,.lookup 46 none,.account 1,.account 2,.asset 13,.quantity 4,
       .scope 0,.write ⟨13,.transfer 1 2 4⟩]⟩ := by decide +kernel
example : read host pool ⟨.returned,[.publish .src,.publish .missing]⟩ = none := rfl
""", ROOT / "formal")

    def test_history_keeps_only_observed_records(self):
        check_bundle(MODEL + BOOK + """
open CodeMoveHistory
open CodeMoveReceipt (projected)
def trapCall := call .perps 0 1 6
-- The guard and the ledger can stop the same prefix for different reasons.
example : reports grant host start [deposit,trapCall,spend] =
    [projected host deposit,projected host trapCall] := by decide +kernel
example : reports veto host start batch =
    [projected host deposit,projected host skipped,projected host spend] := by decide +kernel
def alternate := {host with
  cover := 800
  options := 900
  convert := fun _ => none
  market := fun key => if key = "spot" then some 7 else some 901}
def view (a : Ledger.Asset) (i : Fin 4) := a = 7 ∧ i ≠ 3
theorem seen : Visible view grant grant host alternate batch := by
  intro c mem
  simp [batch] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> constructor
  all_goals first | exact fun _ => ⟨by unfold view; decide,fun _ _ _ => rfl⟩
                  | simp [Reads,deposit,skipped,spend,refund,call,host,alternate,grant,outcome,
                      flags,expected]
example (hidden : Nat) (xs ys : List CodePolicy.Loaded)
    (left : CodeMoveImage.Bundle xs) (right : CodeMoveImage.Bundle ys) :
    (walk xs grant host start batch).map (fun x => (x.1,x.2.isSome)) =
    (walk ys grant alternate (opening hidden) batch).map (fun x => (x.1,x.2.isSome)) := by
  have same : Agree view start (opening hidden) := by
    rintro a i ⟨rfl,diff⟩
    simp [start,opening,diff]
  exact (private_history left right same seen).1
""", ROOT / "formal")

    @staticmethod
    def _seed_fixture():
        # A halt-only public root keeps the synthetic file separate from the
        # private helper. Give every helper PC the transfer permission bit.
        program = _words("seed")
        slots = [0] * 20
        slots[3], slots[19] = 1, _pointer(_frame(QUANTITY, bytes(5), 0), 16)
        seed = _file("launchpad.liquidity_executor", slots, [0x49000000] * 466 + program,
                     [_call(466, 64, (7, 7, 8, 2))])
        labels = sum(1 << (5 * (466 + i)) for i in range(len(program)))
        return MODEL + BOOK + f"""
def file : CodeImage.File := {seed}
def loaded : CodePolicy.Loaded := ⟨file,[⟨"main",0,0⟩],
  CodeImage.certify {labels:#x} 10 [[]] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
""" + """
def first := {deposit with kind := Kind.seed}
def second := {spend with kind := Kind.seed}
def calls := [first,skipped,second]
"""

    def test_history_stops_before_missing_image(self):
        check_bundle(self._seed_fixture() + """
open CodeMoveHistory (walk)
open CodeMoveReceipt (projected)
-- The denied call has a receipt. The following missing image is never queried.
example : (walk [loaded] veto host start (calls ++ [pool])).map (fun x => (x.1,x.2.isSome)) =
    some (calls.map (projected host),false) := by decide +kernel
example : (walk [loaded] grant host start (calls ++ [pool])).isNone := by decide +kernel
example : (walk [loaded] grant host start calls).map (fun x => (x.1,x.2.map balances)) =
    some (calls.map (projected host),some (3,4,5,18)) := by decide +kernel
""", ROOT / "formal")

    def test_executable_seed_batch_and_missing_image(self):
        check_bundle(self._seed_fixture() + """
example : CodeMoveImage.scan [loaded] .seed = true := by decide +kernel
example : CodeMoveBatch.collect [loaded] host calls =
    some [⟨7,.transfer 0 1 9⟩,⟨7,.transfer 1 2 5⟩] := rfl
example : balances (CodeMoveBatch.commit [loaded] grant host start calls) = (3,4,5,18) :=
  by decide +kernel
example : CodeMoveBatch.run [loaded] veto host start calls = none := rfl
example : CodeMoveBatch.commit [loaded] veto host start calls = start := rfl
example : CodeMoveBatch.dispatch [] host skipped = none := rfl
example : CodeMoveBatch.collect [loaded] host [first,spend] = none := rfl
example : CodeMoveBatch.commit [loaded] grant host start [first,spend] = start := rfl
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
