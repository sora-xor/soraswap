# SPDX-License-Identifier: Apache-2.0
"""Check fresh initialization, typed farm cells, default carry and disjoint position frames."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_farm_image import _farm, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeFarmStorage
import SoraSwap.FarmPostedExamples
open SoraSwap CodeFarmStorage
open FarmPostedExamples (opening staked unit venue)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
def rewards : FarmCustody.Venue 3 := ⟨1,10,23,1,by decide,9⟩
"""


class FarmStorageTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeFarmStorage", "SoraSwap.FarmPostedExamples")

    def test_fresh_initialization_from_checked_writes(self):
        check_bundle(MODEL + f"def farm : CodeImage.File := {_farm(_table(), _words())}\n" + """
def initial := FarmCalls.initial opening 37
#guard writes farm rewards 37 == some (globals rewards initial)
#guard globals rewards initial ==
  [(34,27,.asset 10),(26,27,.asset 23),(29,22,.account 1),(35,2,.quantity 9),
   (15,2,.quantity 0),(38,2,.quantity 0),(31,2,.quantity 0),(36,4,.integer 37),
   (37,4,.integer 37),(3,4,.integer 0),(16,7,.decimal 0),(17,2,.quantity 0)]
#guard (deploy farm rewards opening 37 none).any fun s =>
  s.farm.slot == 37 && s.ledger.balance 10 0 == 6*unit &&
    s.positions.isEmpty && s.payments.isEmpty && s.funds 0 == 0
#guard (deploy farm rewards opening 37 (some staked)).isNone
#guard (unpack rewards opening ((globals rewards initial).set 8 (37,4,.integer 36))).isNone
#guard (unpack rewards opening ((globals rewards initial).set 0 (34,27,.asset 23))).isNone
#guard (unpack rewards opening (globals rewards initial).reverse).isNone
#guard (assignment rewards 37 (.payment 1656 44 [])).isNone
example {x : CodePolicy.Loaded} (ok : CodeFarmImage.Checked x) (h : Nat) :
    deploy x.file rewards opening h none = some (FarmCalls.initial opening h) :=
  fresh ok rewards opening h none
""", ROOT / "formal")

    def test_all_map_keys_and_zero_carry(self):
        check_bundle(MODEL + """
def book : FarmCalls.Snapshot 3 := {staked with
  positions := [("a",0,⟨21,82,0,11,2⟩),("b",2,⟨14,79,3,1,7⟩)]}
def stored := fun _ : String => true
def sparse := fun _ : String => false
#guard cells book stored "a" == [(20,22,.account 0),(1,2,.quantity 21),(14,2,.quantity 11),
    (5,4,.integer 82),(6,7,.decimal 0),(32,2,.quantity 2)]
#guard cells book sparse "a" == [(20,22,.account 0),(1,2,.quantity 21),(14,2,.quantity 11),
    (5,4,.integer 82),(32,2,.quantity 2)]
#guard cells book sparse "b" == cells book stored "b"
#guard (cells book sparse "b").lookup 6 == some (7,.decimal 3)
#guard (cells book stored "unregistered").isEmpty
example {x : CodePolicy.Loaded} (ok : CodeFarmImage.Checked x) (p : Staking.Farm.Position)
    (present : Bool) (item : Nat × Option Nat × Nat × AssetABI.Kind)
    (hit : item ∈ (globals rewards book).map (schema none) ++
      (row present (2 : Fin 3) p).map (schema (some 0))) :
    ∃ f ∈ CodeFarmABI.fields, (f.index,f.key,f.schema,f.ty) = item ∧ CodeFarmABI.typed x.file f :=
  typed ok rewards book 2 p present item hit
""", ROOT / "formal")

    def test_other_name_unchanged_across_all_methods(self):
        check_bundle(MODEL + """
def requests : List (FarmCalls.Request 3) :=
  [⟨5,0,PostedExamples.allow,.fundRewards (2*unit)⟩,
   ⟨5,0,PostedExamples.allow,.stake "beta" unit⟩,
   ⟨7,0,PostedExamples.allow,.syncSlot⟩,
   ⟨7,0,PostedExamples.allow,.claim "beta"⟩,
   ⟨8,0,PostedExamples.allow,.unstake "beta" unit⟩]
def final := FarmProgram.run venue staked requests
#guard final.positions.length == 2 && final.payments.length > 1
#guard cells final (fun _ => true) "alpha" == cells staked (fun _ => true) "alpha"
#guard cells final (fun _ => true) "beta" != cells staked (fun _ => true) "beta"
example {n : Nat} (v : FarmCustody.Venue n) (s : FarmCalls.Snapshot n)
    (a b : CodeFarmViews.Stored) (rs : List (FarmCalls.Request n)) (key : String)
    (different : ∀ r ∈ rs, FarmTicket.position r.action ≠ some key)
    (same : a key = b key) :
    cells (FarmProgram.run v s rs) a key = cells s b key := interval different same
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
