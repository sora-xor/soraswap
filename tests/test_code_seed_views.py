# SPDX-License-Identifier: Apache-2.0
"""Executor read-only routes, public values and storage lookups."""
import unittest

from lean_test_support import build_lean_modules
from test_code_seed_admin import MODEL as ADMIN, ROOT
from check_asset_access import check_bundle

MODEL = ADMIN.replace("import SoraSwap.CodeSeedAdmin", "import SoraSwap.CodeSeedViews") + """
open CodeSeedViews
def reply (v : View) := read image row 5 v
def value (v : View) := (reply v).map Reply.values
def keys (v : View) := (reply v).map fun r => r.reads.map Prod.fst
"""


class SeedViewsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeSeedViews")

    def test_interpreted_keys_and_values(self):
        check_bundle(MODEL + """
#guard views.map (·.action.name) ==
  ["execution_account","executor_config","liquidity_state","main","seed_count"]
#guard value .subject == some [.account 5] && keys .subject == some []
#guard value .config == some [.bytes [0,42,255],.asset 10,.asset 20,.account 0,.account 1,
  .account 2,.account 3,.integer 1]
#guard keys .config == some [4,6,8,0,9,10,11,12]
#guard value .state == some [.integer 5,.quantity 11,.quantity 13,.quantity 17,.integer 37]
#guard keys .state == some [18,21,22,23,24]
#guard value .main == some [.integer 1] && keys .main == some [16]
#guard value .count == some [.integer 5] && keys .count == some [18]
#guard views.all fun v =>
  let i := {v.input with flag := true, test := fun _ => true}
  let trace := CodeSeedGuards.inspect image i
  trace == some v.result && (trace.map (fun r => (CodeSeedDecode.effects r).log)) == some [] &&
    observe image row 5 i == reply v
#guard (observe image row 5 (input row (host 0) (.pause 0))).isNone
#guard (observe image row 5 (input row (host 0) (.permission 2 true))).isNone
""", ROOT / "formal")

    def test_public_store_from_four_views_without_matching_subject(self):
        check_bundle(MODEL + """
def rebuild (answer : View → Option (List (Value 6))) :=
  (recover answer).map (fun (s,p) => (storage s,p))
#guard rebuild value == some (storage row,5)
#guard rebuild (fun v => if v = .count then none else value v) == some (storage row,5)
#guard [View.subject,.main,.config,.state].all fun missing =>
  (recover fun v => if v = missing then none else value v).isNone
#guard (recover fun v => if v = .main then some [.integer 2] else value v).isNone
#guard (recover fun v => if v = .state then some [.quantity 5,.quantity 11,
  .quantity 13,.quantity 17,.integer 37] else value v).isNone
#guard read image row 2 .subject != reply .subject && read image row 2 .config == reply .config
example {x : CodePolicy.Loaded} (ok : CodeSeedImage.Checked x) (s : Store 6)
    (eq : ∀ v, read x.file s 5 v = read x.file row 2 v) : False :=
  (show (5 : Fin 6) ≠ 2 by decide) ((indistinguishable ok ok s row 5 2).mp eq).2
""", ROOT / "formal")

    def test_adaptive_reader_and_observable_pause(self):
        check_bundle(MODEL + """
def choose : Choose 6
  | [] => some .count
  | [(.count,⟨[.integer 5],_⟩)] => some .config
  | _ => none
def seen (b : Book 6 Nat) := session (read image b.store 5) choose 6 []
def grant := call 0 (.permission 2 true)
def granted := commit image book grant
def resumed := commit image granted (call 0 (.pause 0))
#guard !(book.granted 4 2) && granted.granted 4 2
#guard seen book == seen granted && seen granted != seen resumed
#guard ((seen book).map (fun xs => xs.map Prod.fst)) == some [.count,.config]
#guard seen {book with store.totals.shares := 90} == seen book
#guard read image {row with totals.shares := 90} 5 .state != reply .state
example {x : CodePolicy.Loaded} (ok : CodeSeedImage.Checked x) (fuel : Nat)
    (next : Choose 6) (rs : List (Call 6 Nat))
    (only : ∀ r ∈ rs, ∃ payload enabled, r.request = .permission payload enabled) :
    session (read x.file (rs.foldl (commit x.file) book).store 5) next fuel [] =
    session (read x.file row 5) next fuel [] :=
  permissions ok book rs only 5 next fuel
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
