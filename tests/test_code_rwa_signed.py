# SPDX-License-Identifier: Apache-2.0
"""Signed RWA admin inputs, first-failure ordering and checked rollback."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_rwa_image import _rwa, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeRwaSigned
open SoraSwap CodeRwaSigned
open CodeRwaSpec (spec)
open CodeRwaDecode (writes packets)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def price : Int := 10^28
def z : CodeRwaSelect.Encoding := ⟨none,none⟩
def deny : Ledger.Admit 3 := fun _ _ => false
def till : Ledger.State 3 := ⟨fun _ => .closed,fun _ => 0,fun _ _ => 0⟩
def current : CodeRwaDirectory.Market 3 := ⟨2,10,20,1,price.toNat,12,5,1,7200⟩
def d : CodeRwaDirectory.Directory 3 2 2 :=
  ⟨till,1,fun k => if k = 0 then some current else none,fun _ => none⟩
def path := projected z d 0 2 7
"""


class RwaSignedTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeRwaSigned")

    def test_signed_bounds_and_guard_priority(self):
        check_bundle(MODEL + """
example (op : Admin) : path op = source d 0 2 op := classified z d 0 2 7 op
example : path (.issue (-price) 0) = .issue .taken ∧
    projected z d 1 2 7 (.issue (-1) 0) = .issue .price ∧
    projected z d 1 2 7 (.issue 1 0) = .issue .supply ∧
    projected z d 1 2 7 (.issue 1 1) = .issue .ok ∧
    projected z d 1 0 7 (.report (-1) 0 (-5)) = .report .missing ∧
    projected z d 0 0 7 (.report (-1) 0 (-5)) = .report .controller ∧
    path (.report (-1) 0 (-5)) = .report .price ∧
    path (.report 0 0 5) = .report .price ∧
    path (.report 1 4 (-5)) = .report .low ∧
    path (.report 1 4 0) = .report .low ∧
    path (.report 1 4 4) = .report .high ∧
    path (.report 1 4 3) = .report .short ∧
    path (.report 1 5 3) = .report .ok ∧
    path (.report price 5 1) = .report .ok := by decide +kernel
example : projected z d 1 0 7 (.window (-1)) = .window .missing ∧
    projected z d 0 0 7 (.window (-1)) = .window .controller ∧
    path (.window (-(2^63))) = .window .low ∧ path (.window 0) = .window .low ∧
    path (.window 1) = .window .ok ∧ path (.window 1000000) = .window .ok ∧
    path (.window 1000001) = .window .high := by decide +kernel
example {x} (ok : CodeRwaImage.Checked x) (p h : Int) (neg : h < 0) :
    execute x.file z deny d 0 2 7 10 20 1 (.report p 5 h) = none :=
  (rollback (op := .report p 5 h) ok z deny d 0 2 7 10 20 1 (Or.inr neg)).1
example {x} (ok : CodeRwaImage.Checked x) (w : Int) :
    CodeRwaSigned.trace x.file z d 0 2 7 (.window w) =
      some (spec (if w < 1 then .window .low
        else if 1000000 < w then .window .high else .window .ok)) :=
  observed ok z d 0 2 7 (.window w)
""", ROOT / "formal")

    def test_abort_traces_and_lossless_success(self):
        image = f"def image : CodeImage.File := {_rwa(_table(), _words())}\n"
        check_bundle(MODEL + image + """
def submit (k : Fin 2) (a : Fin 3) := execute image z deny d k a 7 10 20 1
def refused (k : Fin 2) (a : Fin 3) (op : Admin) (code : Nat) :=
  match CodeRwaSigned.trace image z d k a 7 op with
  | none => false
  | some r => decide (r.final = CodeRwaMachine.End.aborted 4 code) && (packets r.log).isEmpty &&
    (writes r.log).isEmpty && (submit k a op).isNone
#guard refused 1 2 (.issue (-price) 0) 4
#guard refused 0 2 (.issue (-price) 0) 3
#guard refused 0 2 (.report (-1) 0 (-1)) 4
#guard refused 0 2 (.report price 0 (-1)) 6
#guard refused 1 2 (.report price 0 (-1)) 1
#guard refused 0 0 (.window (-1)) 2
#guard refused 0 2 (.window (-(2^63))) 16
def created := (submit 1 2 (.issue 1 12)).getD d
def changed := (submit 0 2 (.report (3*price/2) 5 3)).getD d
def resized := (submit 0 2 (.window 1000000)).getD d
#guard (created.markets 1).map (fun w => (w.price,w.total)) == some (1,12)
#guard (changed.markets 0).map (fun w => (w.price,w.total,w.status,w.reserved)) ==
  some (3*10^28/2,5,3,5)
#guard (resized.markets 0).map (·.window) == some 1000000
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
