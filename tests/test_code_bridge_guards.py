# SPDX-License-Identifier: Apache-2.0
"""Concrete bridge host answers, unique paths, and method-specific storage and publication limits."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_bridge_image import _bridge, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeBridgeDeterminism
import SoraSwap.CodeBridgeFootprint
open SoraSwap
open CodeBridgeMachine (Event Cell Path interpret)
open CodeBridgeSpec (spec paths key route ticket asset)
open CodeBridgeGuards (reply expected)
open CodeBridgeSelect (Encoding Registration compact select)
open CodeBridgeDeterminism (host path Consistent Responses diverge)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

def full : Encoding := ⟨true,true,true,true,true,true,true⟩
def catalog : Settlement.Registry 4 :=
  ⟨fun r => r+10,fun k => k+100,fun _ => 1,fun k => if k = 16 then 81 else 0⟩
def controls : Settlement.Controls 4 := ⟨fun r => r ≤ 6,fun r => r ≠ 2,fun coin => coin = 113,3⟩
def till : Ledger.State 4 :=
  ⟨fun _ => .unlimited,fun _ => 12,fun _ i => if i = 1 then 5 else if i = 0 then 7 else 0⟩
def cash : Settlement.State 4 :=
  {Settlement.initial till with
    locked := fun k => if k = 15 then 5 else 0
    nextNonce := fun r => if r = 5 then 2 else 1
    outbound := fun i => if i = 40 then some ⟨5,0,70,5,1⟩ else none
    consumed := fun i => i == 41}
def state : BridgePosted.State 4 :=
  ⟨cash,fun k => if k = 15 then some ⟨115,0,0,28,3⟩ else none⟩
def cfg : BridgePosted.Manager 4 :=
  ⟨"bridge",true,true,1,10,3,catalog,controls,[14,15],fun _ => none,toString,
    by simp,fun _ => true⟩
def send (r i q : Nat) : Settlement.Call 4 := ⟨r,i,q,.send 0 70⟩
def recv (r i q : Nat) (dst : Fin 4) : Settlement.Call 4 := ⟨r,i,q,.receive 3 dst⟩
def ask (z : Encoding) (e : Settlement.Call 4) : Responses := reply (.relay catalog e) (z,controls,cash)
def fits (h : Responses) (p : Path) := (spec p).log.all fun v => expected p v == h v
def change (h : Responses) (event : Event) (value : Option Bool) : Responses :=
  fun v => if v == event then value else h v
"""


class BridgeGuardsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeBridgeDeterminism", "SoraSwap.CodeBridgeFootprint")

    def test_listing_inputs_and_early_abort(self):
        check_bundle(MODEL + """
def offer : Registration 4 := ⟨true,1,10,3,0,16,116,81,28⟩
def register (r : Registration 4) : Responses := reply (.listing r) state.book
def paid := register offer
def fee := Event.test 0x1014e (.field 46) (.lit 36)
def high := Event.test 0x1010d .decimals (.lit 56)
def dup := Event.lookup (key 22 .assetKey)
example : paid dup = some false ∧ register {offer with key := 15} dup = some true ∧
    paid (.lookup (key 22 .route)) = none ∧ paid (.lookup (.lit 22)) = none ∧
    paid (.lookup (.lit 44)) = some true := by decide +kernel
example : paid high = some true ∧ register {offer with decimals := 29} high = some false ∧
    register {offer with decimals := -1} (.test 0x1010f .decimals (.lit 6)) = some false ∧
    register {offer with home := -1} (.test 0x1010f .domain (.lit 6)) = some false ∧
    paid (.test 0x1010f .domain (.lit 6)) = some true := by decide +kernel
example : paid fee = some true ∧ register {offer with fee := 0} fee = some false ∧
    paid (.test 0x1014e (.lit 36) (.field 46)) = some false ∧
    paid (.test 0x1014e .qty (.lit 36)) = none ∧ paid (.test 0xffff .domain (.lit 6)) = none ∧
    paid (.test 0x5f (.field 37) .authority) = some false ∧
    register {offer with caller := 1} (.test 0x5f (.field 37) .authority) = some true := by decide +kernel
example : fits paid (.register .paid) ∧ ¬ fits (change paid fee (some false)) (.register .paid) ∧
    ¬ fits (change paid high none) (.register .paid) ∧
    ¬ fits (change paid dup (some true)) (.register .paid) := by decide +kernel
-- A duplicate aborts before decimal and fee checks.
def blocked := register {offer with key := 15}
example : fits (change blocked high none) (.register .duplicate) ∧
    fits (change blocked fee (some false)) (.register .duplicate) ∧
    high ∉ (spec (.register .duplicate)).log := by decide +kernel
example : CodeBridgeGuards.Answers (.register .paid) (.listing offer) state.book :=
  CodeBridgeGuards.registration state.book offer
""", ROOT / "formal")

    def test_presence_keys_defaults_and_route_controls(self):
        check_bundle(MODEL + """
def pauseKey : Cell := .key 32 (.encoded 31 (.field 57))
def first := ask compact (send 4 42 1)
def next := ask compact (send 5 42 1)
def fullFirst := ask full (send 4 42 1)
example : first (.lookup (route 4)) = some true ∧ first (.lookup (route 27)) = some true ∧
    first (.lookup (route 48)) = some false ∧ first (.lookup (asset 34)) = some false ∧
    first (.lookup (asset 33)) = some false ∧ first (.lookup pauseKey) = some false ∧
    first (.lookup (ticket 47)) = some false := by decide +kernel
example : next (.lookup (route 48)) = some true ∧ next (.lookup (asset 34)) = some true ∧
    ask compact (send 6 42 1) (.lookup (asset 33)) = some true ∧
    ask compact (send 4 40 1) (.lookup (ticket 47)) = some true ∧
    fullFirst (.lookup (route 48)) = some true ∧ fullFirst (.lookup (asset 34)) = some true ∧
    fullFirst (.lookup (asset 33)) = some true ∧ fullFirst (.lookup pauseKey) = some true := by decide +kernel
example : next (.lookup (ticket 48)) = none ∧ next (.lookup (route 34)) = none ∧
    next (.lookup (asset 32)) = none ∧ next (.lookup (.key 32 (.encoded 3 (.field 57)))) = none ∧
    next (.lookup (.key 32 (.encoded 31 (.field 4)))) = none := by decide +kernel
example : ask compact (send 7 42 1) (.lookup (route 4)) = some false ∧
    ask full (send 7 42 1) (.lookup (route 4)) = some true ∧
    ask full (send 7 42 1) (.lookup (route 27)) = some false ∧
    ask compact (send 2 42 1) (.lookup (route 17)) = some false ∧
    ask full (send 2 42 1) (.test 0x1010a (.field 17) (.lit 16)) = some false ∧
    ask compact (send 3 42 1) (.lookup pauseKey) = some true ∧
    ask compact (send 3 42 1) (.test 0x1010a (.field 32) (.lit 6)) = some false := by decide +kernel
example : select compact catalog controls cash (send 7 42 1) = .denied false .key ∧
    select full catalog controls cash (send 7 42 1) = .denied false .owner ∧
    select compact catalog controls cash (send 2 42 1) = .denied false (.disabled false) ∧
    select full catalog controls cash (send 2 42 1) = .denied false (.disabled true) ∧
    select compact catalog controls cash (send 3 42 1) = .denied false .paused := by decide +kernel
""", ROOT / "formal")

    def test_proof_authority_recipient_reserves_and_replay(self):
        check_bundle(MODEL + """
def proof := Event.test 0x5f .authority (.field 18)
def enough := Event.test 0x1014d .qty (.field 34)
def unused := Event.test 0x1010a (.field 40) (.lit 6)
def vault := Event.test 0x5f (.field 59) .recipient
def release := ask compact (recv 5 42 5 2)
def retired := ask compact (recv 5 42 5 1)
def bad : Settlement.Call 4 := ⟨5,42,5,.receive 2 3⟩
example : release proof = some true ∧ ask compact bad proof = some false ∧
    release vault = some false ∧ retired vault = some true ∧
    retired (.test 0x5f .recipient (.field 59)) = some true ∧
    release (.test 0x5f .authority .recipient) = some false ∧
    select compact catalog controls cash bad = .unauthorized := by decide +kernel
example : release enough = some true ∧ ask compact (recv 5 42 6 2) enough = some false ∧
    ask compact (recv 5 42 0 2) (.test 0x1014e .qty (.lit 36)) = some false ∧
    release (.lookup (ticket 40)) = some false ∧
    ask full (recv 5 42 5 2) unused = some true ∧
    ask compact (recv 5 41 5 2) (.lookup (ticket 40)) = some true ∧
    ask compact (recv 5 41 5 2) unused = some false := by decide +kernel
def released := Path.finalize false (.released false false)
example : fits release released ∧ ¬ fits retired released ∧
    ¬ fits (change release enough (some false)) released ∧
    ¬ fits (change release proof none) released ∧
    ¬ fits (change release (.lookup (asset 34)) (some false)) released ∧
    ¬ fits (change release vault (some true)) released := by decide +kernel
example : CodeBridgeGuards.Answers released (.relay catalog (recv 5 42 5 2))
    (compact,controls,cash) := CodeBridgeGuards.relay compact catalog controls cash (recv 5 42 5 2)
""", ROOT / "formal")

    def test_same_method_unique_path_for_reached_replies(self):
        check_bundle(MODEL + """
def lock := BridgePosted.Action.relay (send 4 42 1)
def p := Path.lock false (.moved false false false)
def q := Path.lock false (.moved true false false)
def h := host compact cfg state 0 lock
def nonce := Event.lookup (route 48)
def changed := change h nonce (some true)
def candidates (op : BridgePosted.Action 4) (answers : Responses) :=
  paths.filter fun t => t.action == CodeBridgeApproval.method op && fits answers t
-- The transfer is identical when the default nonce is explicitly present.
-- The two presence replies disagree on the common prefix.
example : CodeBridgeDecode.packets (spec p).log = CodeBridgeDecode.packets (spec q).log ∧
    expected p nonce = some false ∧ expected q nonce = some true ∧
    diverge p q (spec p).log (spec q).log = true ∧
    diverge p p (spec p).log (spec p).log = false := by decide +kernel
#guard candidates lock h == [p]
#guard candidates lock changed == [q]
#guard candidates lock (change h nonce none) == []
#guard candidates lock (change h (.lookup (ticket 40)) (some true)) == [p]
def credit := BridgePosted.Action.relay (recv 6 42 1 2)
def request := BridgePosted.Action.register (n := 4) 16 116 81 28
#guard candidates credit (host compact cfg state 3 credit) == [.finalize false (.minted false)]
#guard candidates request (host compact cfg state 0 request) == [.register .paid]
#guard candidates request (host compact cfg state 1 request) == [.register .treasury]
example {x} (ok : CodeBridgeImage.Checked x) :
    Consistent h p (spec p).log ∧ ¬ Consistent h q (spec q).log := by
  refine ⟨CodeBridgeDeterminism.matchesHost compact cfg state 0 lock,?_⟩
  intro wrong
  have same := CodeBridgeDeterminism.determined ok compact cfg state 0 lock q (spec q) rfl
    (CodeBridgeTrace.image ok q) wrong
  exact (by decide +kernel : q ≠ p) same.1
""", ROOT / "formal")

    def test_all_compiled_paths_and_method_footprints(self):
        image = _bridge(_table(), _words())
        check_bundle(MODEL + f"def image : CodeImage.File := {image}\n" + """
open CodeBridgeFootprint (allowed reads writes published)
def inspected (p : Path) := match interpret image p with
  | none => false
  | some r => r.log.all (allowed p) && match r.final with
    | .returned _ => (CodeBridgeDecode.writes r.log).map Prod.fst == writes p
    | .aborted _ _ => (CodeBridgeDecode.packets r.log).isEmpty && (CodeBridgeDecode.writes r.log).isEmpty
#guard paths.length == 91 && paths.all inspected
def domestic := Path.lock false (.moved false false false)
def burn := Path.lock false (.burned false)
def mint := Path.finalize false (.minted false)
def retire := Path.finalize false (.vault false false)
example : writes (.register .paid) = [22,23,33,28,54].map (fun i => key i .assetKey) ∧
    writes burn = [ticket 47,ticket 49,ticket 50,ticket 51,ticket 52,ticket 53,route 48] ∧
    writes domestic = asset 34 :: writes burn ∧ writes mint = [ticket 40] ∧
    writes retire = [asset 34,ticket 40] := by decide +kernel
example : allowed domestic (.lookup (route 48)) ∧ ¬ allowed domestic (.lookup (ticket 48)) ∧
    ¬ allowed domestic (.lookup (ticket 40)) ∧ ¬ allowed mint (.lookup (ticket 47)) ∧
    ¬ allowed (.register .paid) (.lookup (route 4)) ∧
    ¬ allowed burn (.write (asset 34) (.encoded 35 .qty)) ∧
    ¬ allowed mint (.write (asset 34) (.encoded 35 .qty)) := by decide +kernel
example : allowed mint (.publish (.field 18)) ∧ ¬ allowed burn (.publish (.field 18)) ∧
    ¬ allowed domestic (.publish .remote) ∧ ¬ allowed mint (.publish .id) ∧
    ¬ allowed (.register .paid) (.publish .assetKey) ∧
    allowed mint (.payment 2013 34 [.recipient,.field 57,.qty]) ∧
    ¬ allowed mint (.payment 2013 34 [.recipient,.field 57,.qty,.id]) := by decide +kernel
example {x p result} (ok : CodeBridgeImage.Checked x) (seen : interpret x.file p = some result) :
    Event.publish .id ∉ result.log := by
  intro visible
  have hit := CodeBridgeFootprint.publication ok seen visible
  have excluded : ∀ action, Cell.id ∉ published action := by intro a; cases a <;> decide +kernel
  exact excluded p.action hit
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
