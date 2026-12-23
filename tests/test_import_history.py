# SPDX-License-Identifier: Apache-2.0
"""Check symbolic receiver joins and a separating queue interpretation."""

from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_import_history as history  # noqa: E402

PROBE = r"""
import Lean
import SoraSwap.ImportHistory
open SoraSwap.ImportHistory
def router : Target := ⟨1,4⟩
def quote : Effect := .child ⟨router,0,true,[50,0]⟩
def swap : Effect := .child ⟨router,2,false,[50,45]⟩
def order : List Effect := [quote,swap]
def recognizeOrder (xs : List Effect) := xs.foldl (test order) 1
example : recognizeOrder [quote,swap] = 3 := rfl
example : recognizeOrder [swap,quote] = 0 := rfl
example : recognizeOrder [swap] = 0 := rfl
example : recognizeOrder [quote] = 2 := rfl
example : recognizeOrder [quote,swap,quote] = 0 := rfl
example : recognizeOrder [quote,.child ⟨router,2,false,[50,44]⟩] = 0 := rfl
example : recognizeOrder [quote,.child ⟨router,1,false,[50,45]⟩] = 0 := rfl
example : recognizeOrder [quote,.child ⟨⟨2,4⟩,2,false,[50,45]⟩] = 0 := rfl
example : recognizeOrder [quote,.child ⟨⟨1,5⟩,2,false,[50,45]⟩] = 0 := rfl

def arms : List History :=
  let a : History := .start
  [a, .append a quote, .append a swap, .append a (.child ⟨⟨1,5⟩,2,false,[]⟩),
   .append a (.child ⟨⟨2,4⟩,2,false,[]⟩), .append a (.transfer 2 5 6 1),
   .append a (.direct 7 []), .append (.append a quote) swap,
   .append (.append a (.transfer 2 5 6 1)) swap,
   .append a (.child ⟨⟨1,5⟩,0,true,[]⟩)]
def next (h : History) : Bool :=
  (summary h).ordinary || (summary h).receiver == .only router
#eval IO.println (Lean.toJson (arms.flatMap fun a => arms.map fun b =>
  next (.branch 1 a b))).compress
"""


class ImportHistoryTests(unittest.TestCase):
    def test_conservative_join_and_order(self):
        build_lean_modules("SoraSwap.ImportHistory")
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
            cwd=ROOT / "formal", input=PROBE, text=True, capture_output=True, timeout=90,
        )
        self.assertEqual(result.returncode, 0, (result.stdout + result.stderr)[:1800])
        # q/s are local views/mutations. v is a view at a different address,
        # a and b are mutations with a changed address or artifact.
        arms = ["", "q", "s", "a", "b", "t", "d", "qs", "ts", "v"]
        expected = [set(a + b) <= set("qvt") or set(a + b) <= set("qs")
                    for a, b in product(arms, repeat=2)]
        self.assertEqual(json.loads(result.stdout), expected)

    def test_changed_receiver_or_missing_prefix(self):
        root = subprocess.check_output(
            ["zsh", "-c", 'source scripts/common.sh; print -r -- "$SORASWAP_IROHA_ROOT"'],
            text=True, cwd=ROOT,
        )
        original = history.sources(Path(root.strip()))
        history.check(*original)
        for i, before, after in [
            (0, "then.receiver.meet(&els.receiver)", "then.receiver.clone()"),
            (0, "then.dispatchable && els.dispatchable", "then.dispatchable || els.dispatchable"),
            (0, "all.extend_from_slice(args)", "all.clear()"),
            (1, "entrypoint: method.entrypoint", "entrypoint: 0"),
            (1, "ledger.receiver != receiver", "false"),
            (1, "binding: Some(signature.binding.clone()),", "binding: None,"),
            (1, "vec![prefix.clone()]", "vec![]"),
            (1, "state.durable.ledger.queued = prefix;", ""),
        ]:
            with self.subTest(change=before):
                changed = list(original)
                self.assertIn(before, changed[i])
                changed[i] = changed[i].replace(before, after)
                with self.assertRaises(ValueError):
                    history.check(*changed)


if __name__ == "__main__":
    unittest.main()
