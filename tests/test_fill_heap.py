# SPDX-License-Identifier: Apache-2.0
"""Compare the 64-slot Lean heap with Iroha's ABI and check compiler drift."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_fill_heap

DRIVER = r"""
mod list;
use list::{ListLayoutV1, LIST_WORD_BYTES_V1};
fn main() {
    let layout = ListLayoutV1::try_new(64,4).unwrap();
    let mut offsets = vec![layout.allocation_bytes().unwrap()];
    for i in 0..64 {
        let start = layout.slot_offset(i).unwrap();
        for len in 0..=65 {
            let expected = (i < len && len <= 64).then_some(start);
            assert_eq!(layout.present_slot_offset(len,i).ok(), expected);
        }
        for j in 0..4 {
            offsets.push(start + j * LIST_WORD_BYTES_V1);
        }
    }
    assert!(layout.slot_offset(64).is_err());
    println!("{offsets:?}");
}
"""

PROBE = r"""
import SoraSwap.FillHeap
open SoraSwap FillHeap
open SwapExecution (Write)
def dirty : Heap := fun _ => .quantity 99999
def order (i : Nat) : Write := ⟨Int.ofNat i - 10, 100+i, 200+i, 300+i⟩
def allRows := (List.range 64).map order
def probe (n : Nat) : List Int := Id.run do
  let some h := publish 8 (init 8 dirty) (allRows.take n) | return []
  let some rows := consume 8 h | return []
  let some last := rows.getLast? | return []
  let .raw count := h 8 | return []
  let .raw capacity := h 16 | return []
  let .quantity beyond := h (addr 8 count 0) | return []
  let .quantity before := h 0 | return []
  return [count,capacity,last.key,last.base,last.quoteReserve,last.fee,beyond,before,
          if (push 8 h (order 64)).isNone then 1 else 0]
example : Allocated (2^64 - 2064) := by unfold Allocated; decide
example : ¬ Allocated (2^64 - 2056) := by unfold Allocated; decide
example : consume 8 (init 8 dirty) = some [] := rfl
example : consume 8 (store (init 8 dirty) 8 (.raw 65)) = none := rfl
example : consume 8 (store (init 8 dirty) 16 (.raw 63)) = none := rfl
example : consume 8 (store (init 8 dirty) 8 (.raw 1)) = none := rfl
#eval bytes :: ((List.range 64).flatMap fun i => (List.range 4).map (addr 0 i))
#eval probe 1
#eval probe 64
#eval (publish 8 (init 8 dirty) (allRows ++ [order 64])).isNone
"""


class FillHeapTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        selected = subprocess.check_output(
            ["zsh", "-c", 'source scripts/common.sh; print -r -- "$SORASWAP_IROHA_ROOT"'],
            text=True, cwd=ROOT,
        )
        cls.iroha = Path(selected.strip())

    def test_addresses_readback_and_capacity(self):
        build_lean_modules("SoraSwap.FillHeap")
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
            cwd=ROOT / "formal", input=PROBE, capture_output=True, text=True, timeout=90,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        offsets, first, last, denied = result.stdout.strip().rsplit("\n", 3)
        self.assertEqual(json.loads(first), [1, 64, -10, 100, 200, 300, 99999, 99999, 0])
        self.assertEqual(json.loads(last), [64, 64, 53, 163, 263, 363, 99999, 99999, 1])
        self.assertEqual(denied, "true")
        with tempfile.TemporaryDirectory() as directory:
            tmp = Path(directory)
            (tmp / "list.rs").write_bytes((self.iroha / "crates/ivm_abi/src/list.rs").read_bytes())
            (tmp / "probe.rs").write_text(DRIVER)
            subprocess.run(
                ["rustc", "--edition=2024", "-Adead_code", tmp / "probe.rs", "-o", tmp / "layout"],
                cwd=self.iroha, check=True, timeout=90,
            )
            actual = json.loads(subprocess.check_output([tmp / "layout"], timeout=10))
        self.assertEqual(json.loads(offsets), actual)
        self.assertEqual(actual, [2064, *range(16, 2064, 8)])

    def test_compiler_drift(self):
        ir = (self.iroha / "crates/kotodama_lang/src/ir.rs").read_text()
        check_fill_heap.check(ir)
        for before, after in (
            ("store_list_element(ctx, list, len, value, &element_ty);", ""),
            ("let has_capacity = emit_binary(ctx, BinaryOp::Lt, len, capacity);",
             "let has_capacity = emit_binary(ctx, BinaryOp::Le, len, capacity);"),
            ("emit_store64_imm(ctx, list, 0, new_len);", "emit_store64_imm(ctx, list, 8, new_len);"),
            ("(word_index, word) in words.into_iter().enumerate()",
             "(word_index, word) in words.into_iter().rev().enumerate()"),
            ("let stride = element_words\n        .checked_mul(8)",
             "let stride = element_words\n        .checked_mul(4)"),
        ):
            with self.subTest(change=before), self.assertRaises(ValueError):
                check_fill_heap.check(ir.replace(before, after))


if __name__ == "__main__":
    unittest.main()
