# SPDX-License-Identifier: Apache-2.0
"""Execute the raw store fold independently of the projected accounting model."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_operator_commit import ASSETS
from test_code_operator_history import MODEL
from test_code_operator_image import ARTIFACT, _operator, _retained, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
SUBJECT = ("import SoraSwap.CodeOperatorPersist\nimport SoraSwap.CodeOperatorPaths\n"
           + MODEL + ASSETS)
CHECKS = """
open CodeOperatorPersist (focus persist)
open CodeOperatorStorage (Store store)
#guard CodeOperatorPaths.concrete.all fun p =>
  let f := CodeOperatorPaths.sample p
  let score := if f.row.any (·.funds.healthy) then 5000 * 10^28 else 0
  match inspect file f, preview file f with
  | some r, some q =>
    store f score (CodeOperatorDecode.writes r.log) ==
      some (CodeOperatorStorage.after f score q.change q.health)
  | some r, none =>
    CodeOperatorDecode.writes r.log ==
      (if p = .withdraw .self then CodeOperatorDecode.changes .withdraw else [])
  | none, _ => false
def consistent (defs : Registry) (s : State 4 3) (scores : Fin 3 → Nat) :
    List (Attempt 4 3) → Bool
  | [] => true
  | a :: xs =>
    let y := CodeOperatorHealth.run file defs s scores [a]
    persist file defs s scores a == some (focus y.1 y.2 a.call) && consistent defs y.1 y.2 xs
def emptyScores : Fin 3 → Nat := fun _ => 0
#guard consistent assets start emptyScores requests
#guard consistent (fun _ => none) start emptyScores requests
def readBack (xs : List (Attempt 4 3)) (a : Attempt 4 3) :=
  let y := CodeOperatorHealth.run file assets start emptyScores xs
  persist file assets y.1 y.2 a
def opened := readBack [] (register 0 0 1)
#guard opened == some (⟨some 0,some 10,some 1,some 10,some 1,some 300,some 0,
  some (10000 * 10^28),some 0,some 0,some 1,none,none,none⟩ : Store 4)
def pair (s : Option (Store 4)) := s.map fun u => (u.bonded,u.pending,u.due,u.delay)
#guard pair (readBack firstSet firstReq) == some (some 600,some 100,some 7220,none)
#guard pair (readBack firstPart (deny (withdraw 130))) ==
  some (some 300,some 400,some 130,some 200)
#guard pair (readBack firstPart (withdraw 130)) == some (some 300,some 0,some 130,some 200)
#guard (readBack firstPart (beat 32 (almost+1))).bind (·.health) == some (almost+1)
#guard (readBack firstPart (beat 32 (-1))).bind (·.health) == some almost
#guard (readBack firstPart claim).bind (·.fees) == some 200
#guard (readBack (firstPart ++ [beat 32 (almost+1)]) claim).bind (·.fees) == some 0
"""

SELF = """
def self : State 4 3 :=
  ⟨till,none,fun _ => some ⟨⟨0,10,0,10,1,300⟩,⟨300,100,130,0,400,0,true,false⟩,32⟩⟩
def scores : Fin 3 → Nat := fun _ => 5000 * 10^28
def f := input assets (withdraw 130).ctx self (withdraw 130).call
def staged := (inspect file f).bind fun r => store f (scores 0) (CodeOperatorDecode.writes r.log)
#guard staged.bind (·.pending) == some 0
#guard (persist file assets self scores (withdraw 130)).bind (·.pending) == some 100
#guard (persist file assets self scores (withdraw 130)).bind (·.due) == some 130
#guard store f (scores 0) [(CodeOperatorSpec.key 29,.encoded 19 (.lit 1))] == none
"""


class OperatorPersistTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeOperatorPersist", "SoraSwap.CodeOperatorPaths")

    def test_all_columns_and_failed_withdrawal(self):
        check_bundle(SUBJECT + f"def file : CodeImage.File := {_operator(_table(), _words())}\n"
                     + CHECKS + SELF, ROOT / "formal")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained OperatorRegistry image")
    def test_retained_image_matches_the_store(self):
        check_bundle(SUBJECT + f"def file : CodeImage.File := {_retained()}\n" + CHECKS + SELF,
                     ROOT / "formal")

    def test_checked_prefix_postcondition(self):
        check_bundle(SUBJECT + """
example {x} (ok : CodeOperatorImage.Checked x) (defs : Registry) (xs : List (Attempt 4 3))
    (a : Attempt 4 3) :
    let s := CodeOperatorHealth.run x.file defs start (fun _ => 0) xs
    let t := CodeOperatorHealth.run x.file defs s.1 s.2 [a]
    CodeOperatorPersist.persist x.file defs s.1 s.2 a =
      some (CodeOperatorPersist.focus t.1 t.2 a.call) :=
  (CodeOperatorPersist.persisted ok till defs xs a).1
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
