# SPDX-License-Identifier: Apache-2.0
"""Read-only RWA entrypoints, independent optional fields and public return tuples."""
from itertools import product
from pathlib import Path
import re
from struct import unpack_from
import unittest

from lean_test_support import build_lean_modules
from test_code_header import ABI, _fields, _header, _row
from test_code_pool_inverse import _signature
from test_code_route_record import _image, _vector
from test_code_rwa_image import ARTIFACT, PUBLIC, SECTIONS, SOURCE, _calls, _errors, _table, _words
from check_asset_access import check_bundle
from code_header import parse

ROOT = Path(__file__).resolve().parents[1]
VIEWS = {"execution_account": (469, 10), "main": (672, 9), "redemption_state": (777, 165),
         "redemption_terms": (942, 145), "rwa_market_state": (1985, 165),
         "settlement_window_slots": (2903, 19)}
MODEL = """
import SoraSwap.CodeRwaRead
open SoraSwap CodeRwaViews CodeRwaViewStep CodeRwaViewTrace
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000
"""


def _complete_words():
    src = (ROOT / "formal/SoraSwap/CodeRwaViews.lean").read_text()
    program = src.split("def known : Program :=", 1)[1].split("def load", 1)[0]
    bodies = re.findall(r"\[([0-9a-fx,\s]+)\]", program)
    words = _words() + [0] * 19
    ranges = [(pc, size) for pc, size, _ in SECTIONS]
    for (pc, size), body in zip(VIEWS.values(), bodies, strict=True):
        row = [int(s, 16) for s in body.split(",")]
        assert len(row) == size
        words[pc:pc + size] = row
        ranges.append((pc, size))
    # The period helper is shared and appears once. Exclude only the bootstrap.
    assert [i for pc, n in sorted(ranges) for i in range(pc, pc + n)] == list(range(1, 2922))
    return words


def _signatures():
    return [_signature(469, 16, [], bytes([5, 7])), _signature(672, 16, [], bytes([5, 0])),
            _signature(777, 80, [6], bytes([1, 4, 0, 0, 0, 5, 0, 5, 2, 5, 2, 5, 0]), 5),
            _signature(942, 64, [6], bytes([1, 3, 0, 0, 0, 5, 1, 5, 2, 5, 0]), 4),
            _signature(1985, 80, [6], bytes([1, 4, 0, 0, 0, 5, 0, 5, 1, 5, 2, 5, 0]), 5),
            _signature(2903, 48, [6], bytes([5, 0]))]


def _manager(words=(), *, calls=None, widths=(4, 3)):
    entries = PUBLIC | {name: pc for name, (pc, _) in VIEWS.items()}
    roots = _vector(*(_row(name.encode(), 4 * pc) for name, pc in entries.items()))
    abi = _vector(*_calls(), *(_signatures() if calls is None else calls))
    body = _fields(_fields(b"RwaMarket"), b"k", ABI, bytes(8), b"x", b"y", bytes(8), bytes(8),
                   roots, abi, bytes(8), _vector(b"a", b"b", _errors()), b"x", b"y")
    slots = _table()
    slots[32], slots[35] = widths
    image = _image(_header(body).split(b"LTLB")[0], slots, words, pc=0)
    return image.replace("dlmm.dlmm_router", "rwa.market")


def _model():
    return MODEL + f"def manager : CodeImage.File := {_manager(_complete_words())}\n"


class RwaViewsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeRwaRead")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained RwaMarket image")
    def test_retained_views_and_writers_cover_all_post_bootstrap_words(self):
        raw = ARTIFACT.read_bytes()
        _, offset, entries = parse(raw)
        expected = PUBLIC | {name: pc for name, (pc, _) in VIEWS.items()}
        self.assertCountEqual(entries, [(name, 4 * pc) for name, pc in expected.items()])
        self.assertEqual(len(raw) - offset, 2922 * 4)
        self.assertEqual(unpack_from("<2921I", raw, offset + 4), tuple(_complete_words()[1:]))
        image = f'⟨"rwa.market",{len(raw)},0x{raw[::-1].hex()},{offset}⟩'
        check_bundle(MODEL + f"def manager : CodeImage.File := {image}\n" + """
#guard signatures manager && constants manager && decide (load manager = known)
#guard CodeRwaABI.signatures manager && decide (CodeRwaBlocks.load manager = CodeRwaBlocks.known)
#guard views.all fun v => (CodeHeader.entries (CodeImage.header manager)).contains
  ((root v).method,(root v).address) && (root v).mask == 0
""", ROOT / "formal")

    def test_headers_roles_and_result_widths(self):
        methods = re.findall(r"view fn (\w+)\(([^)]*)\) authorize\((\w+)\) -> ([^{]+)\{", SOURCE)
        self.assertCountEqual([(fn, args.strip().rstrip(","), role, out.strip())
                               for fn, args, role, out in methods], [
            ("main", "", "anyone", "int"), ("execution_account", "", "anyone", "AccountId"),
            ("rwa_market_state", "Name market_id", "anyone", "(int, decimal, quantity, int)"),
            ("settlement_window_slots", "Name market_id", "anyone", "int"),
            ("redemption_state", "Name redemption_id", "anyone", "(int, quantity, quantity, int)"),
            ("redemption_terms", "Name redemption_id", "anyone", "(decimal, quantity, int)"),
        ])
        grants = ",".join(f'⟨"rwa.market.{fn}",false,.{role},.none⟩' for fn, _, role, _ in methods)
        lines = [MODEL, f"def grants : List AssetAccess.Entry := [{grants}]",
                 f"def good : CodeImage.File := {_manager()}",
                 "example : signatures good = true ∧ constants good = true := by decide +kernel",
                 f"#guard !constants {_manager(widths=(3, 3))}",
                 f"#guard !constants {_manager(widths=(4, 4))}"]
        calls = _signatures()
        for i, call in enumerate(calls):
            # Change the last result leaf while preserving the frame and tuple shape.
            changed = calls.copy()
            changed[i] = call[:-1] + bytes([call[-1] ^ 1])
            lines.append(f"#guard !signatures {_manager(calls=changed)}")
        lines += [f"#guard !signatures {_manager(calls=calls + [calls[0]])}",
                  f"#guard !signatures {_manager(calls=calls[:-1])}"]
        check_bundle("\n".join(lines) + """
example : views.length = 6 ∧ views.Nodup ∧ views.map View.width = [1,1,4,1,4,3] ∧
    views.all (fun v => decide (access grants v)) = true ∧
    views.all (fun v => decide (¬ access (grants ++ grants) v)) = true ∧
    views.all (fun v => decide (¬ access (grants.map fun e => {e with mutable := true}) v)) = true ∧
    views.all (fun v => decide (¬ access (grants.map fun e => {e with role := .admin}) v)) = true :=
  by decide +kernel
""", ROOT / "formal")

    def test_independent_presence_cases(self):
        paths = [".main", ".subject"]
        for name, width in [("market", 4), ("state", 4), ("terms", 3), ("window", 1)]:
            paths.extend(f".{name} {' '.join(bits)}" for bits in product(("false", "true"), repeat=width))
        check_bundle(_model() + f"def paths : List Case := [{','.join(paths)}]\n" + """
example : paths.length = 44 ∧ paths.Nodup := by decide +kernel
example (p : Case) : p ∈ paths := by
  cases p with
  | main | subject => decide +kernel
  | market a b c d | state a b c d =>
    cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
  | terms a b c => cases a <;> cases b <;> cases c <;> decide +kernel
  | window w => cases w <;> decide +kernel
example : load manager = known := by decide +kernel
#guard paths.all fun p => match interpret manager p with
  | none => false
  | some r => r == spec p && r.values.length == p.view.width &&
    r.log.all (fun e => match e with | .lookup _ => true | _ => false)
example : (spec (.market false true false true)).values = [.lit 21,.field 26,.lit 23,.field 29] ∧
    (spec (.state true false true false)).values = [.lit 12,.lit 23,.field 31,.lit 21] ∧
    (spec (.terms false true true)).values = [.lit 22,.field 31,.field 34] ∧
    (spec (.window false)).values = [.lit 54] := by decide +kernel
""", ROOT / "formal")

    def test_six_mutated_view_bodies_and_shared_helper(self):
        words = _complete_words()
        changes = [(471, 0x62010021, ".subject"), (676, 0x311D1B01, ".main"),
                   (793, 0x340A0002, ".state true true true true"),
                   (1049, 0x350B0020, ".terms true true true"),
                   (2001, 0x340A000D, ".market true true true true"),
                   (2913, 0x4601FFBC, ".window true"), (2859, 0x340A000D, ".window false")]
        checks = ["def change (pc diff : Nat) := {manager with raw := "
                  "manager.raw ^^^ (diff <<< (8*manager.offset + 32*pc))}"]
        for pc, replace, case in changes:
            checks.append(f"def bad{pc} := change {pc} {words[pc] ^ replace}")
            checks.append(f"#guard decide (load bad{pc} ≠ known) && (interpret bad{pc} ({case})).isNone")
        check_bundle(_model() + "\n".join(checks) + """
-- A writer or transfer service in place of a lookup must stop the view.
#guard (interpret (change 795 1) (.state true true true true)).isNone
#guard (interpret (change 795 0x7c) (.state true true true true)).isNone
""", ROOT / "formal")

    def test_opaque_accounts_and_frozen_redemption_terms(self):
        check_bundle(_model() + """
open CodeRwaRead (Windows Query read resolve Accurate answer publicData)
def windows : Windows 2 := fun k => if k = 0 then some 99 else none
def directory (owner controller : Fin 8) : CodeRwaDirectory.Directory 8 3 2 :=
  ⟨⟨fun _ => .closed,fun _ => 0,fun _ _ => 0⟩,6,
    fun k => if k = 0 then some ⟨controller,10,20,1,9*10^28,40,5,3,99⟩ else none,
    fun i => if i = 1 then some (0,⟨owner,5,2*10^28,10,7207,1⟩) else none⟩
def d := directory 2 4
def other := directory 7 0
def ask := read manager d windows
example : resolve d windows (.market 0) (.field 2) = none ∧
    resolve d windows (.state 1) (.field 13) = none ∧
    resolve d windows (.terms 1) (.field 13) = none ∧
    resolve d windows (.terms 1) (.field 30) = none := by decide +kernel
example {x} (ok : CodeRwaViews.Checked x) (q : Query 3 2) :
    read x.file d windows q = read x.file other windows q := by
  have fits (a b : Fin 8) : Accurate (directory a b) windows := by
    intro k
    by_cases hit : k = 0 <;> simp [directory,windows,hit]
  unfold d other
  rw [CodeRwaRead.exact ok (fits 2 4),CodeRwaRead.exact ok (fits 7 0)]
  cases q <;> simp [answer,publicData,directory,CodeRwaRead.summarize]
#guard ask .main == some [1] && ask .subject == some [6]
#guard ask (.market 0) == some [1,9*10^28,40,3] && ask (.market 1) == some [0,0,0,0]
#guard ask (.window 0) == some [99] && ask (.window 1) == some [7200]
#guard ask (.state 1) == some [1,5,10,1] && ask (.state 0) == some [0,0,0,0]
#guard ask (.terms 1) == some [2*10^28,10,7207] && ask (.terms 2) == some [0,0,0]
#guard [Query.main,.subject,.market 0,.market 1,.window 0,.window 1,.state 1,.terms 1].all
  fun q => ask q == read manager other windows q && ask q == some (answer (publicData d) q)
example : ¬ Accurate d (fun _ => none) := fun h => absurd (h 0) (by decide +kernel)
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
