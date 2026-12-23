# SPDX-License-Identifier: Apache-2.0
"""Lean checks of KRV1 transfer inputs, point openings and staged observations."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeMoveFootprint
import SoraSwap.StatePrincipals
open SoraSwap
open CodeMoveSpec (Call)
open CodeMoveStorage (Snapshot location present read ready host)
open CodeMoveSnapshot (verify Supports exact_check)
open CodeMoveOpening (staged keys journal)
open CodeMoveFootprint (lookups)
open StatePrincipals (codec settlement assetRaw accountRaw assetPath)
open StateRoot (Bytes)
open StateJournal (Event needed accepts)
open StatePoint (commitment)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

def blank : Snapshot :=
  ⟨codec, fun k => (CodeMoveBlocks.site k).owner, fun _ => none,
   fun text => if text = settlement then some 7 else none, fun _ => none⟩
def cover : Call 2 := ⟨.cover,0,1,7,9,"",0⟩
def options := {cover with kind := CodeMoveSpec.Kind.options}
def margin := {cover with kind := CodeMoveSpec.Kind.margin,market := "spot"}
def collateral := (location blank .collateral "spot").getD []
def vault := (location blank .vault "spot").getD []
def market (a v : Option Bytes) : Snapshot :=
  {blank with db := fun p => if p = collateral then a else if p = vault then v else none}
def good := market (some assetRaw) (some accountRaw)
"""


class MoveStorageTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeMoveFootprint", "SoraSwap.StatePrincipals")

    def test_scalar_records_and_malformed_values(self):
        check_bundle(MODEL + """
def scalar (value : Bytes) := {blank with db := fun p => if p = assetPath then some value else none}
def opt := {blank with
  db := fun p => if location blank .options "" = some p then some assetRaw else none}
theorem valid : read (scalar assetRaw) .cover "" = some 7 ∧ read opt .options "" = some 7 :=
  by decide +kernel
example : location blank .cover "" = some assetPath ∧
    read opt .cover "" = none ∧ read (scalar assetRaw) .options "" = none ∧
    read (scalar accountRaw) .cover "" = none ∧ read (scalar (assetRaw ++ [0])) .cover "" = none ∧
    read {scalar assetRaw with resolve := fun _ => none} .cover "" = none := by decide +kernel
example : ready blank cover = false ∧ ready blank {cover with destination := 0} = true ∧
    ready blank options = false ∧ ready blank {options with quantity := 0} = true ∧
    ready (scalar []) cover = false ∧ ready (scalar assetRaw) cover = true := by decide +kernel
-- The zero fallback in the host projection cannot authorize a missing asset.
example {files} (images : CodeMoveImage.Bundle files) :
    verify files blank {cover with asset := 0} = false ∧
    verify files (scalar assetRaw) cover = true ∧ verify files opt options = true := by
  refine ⟨?_,(exact_check images (by decide)).mpr ?_,(exact_check images (by decide)).mpr ?_⟩
  · simp only [verify,show ready blank {cover with asset := 0} = false by decide +kernel,
      Bool.false_and]
  · exact ⟨by decide,valid.1⟩
  · exact ⟨by decide,valid.2⟩
""", ROOT / "formal")

    def test_market_reads_and_privacy(self):
        check_bundle(MODEL + """
def absent := market none (some accountRaw)
def noVault := market (some assetRaw) none
def broken := market (some accountRaw) (some accountRaw)
def changed := market (some assetRaw) (some [])
example : collateral ≠ vault ∧ location blank .collateral "other" ≠ some collateral ∧
    location blank .vault "other" ≠ some vault ∧
    ready blank {margin with market := "bad#key"} = false ∧
    ready good margin = true ∧ present absent .vault "spot" = true ∧
    present absent .collateral "spot" = false ∧ ready absent margin = true ∧
    read noVault .collateral "spot" = some 7 ∧ present noVault .vault "spot" = false ∧
    ready noVault margin = true ∧ ready broken margin = false ∧
    ready (market (some accountRaw) none) margin = true := by decide +kernel
example {files} (images : CodeMoveImage.Bundle files) :
    verify files good margin = true ∧ verify files changed margin = true ∧
    verify files absent margin ≠ true ∧ verify files noVault margin ≠ true ∧
    verify files broken margin ≠ true ∧ verify files good {margin with asset := 8} ≠ true := by
  simp only [ne_eq]
  repeat' rw [exact_check images (by decide)]
  simp only [Supports,margin]
  decide +kernel
-- A vault lookup tests presence only. Change both its bytes and an unrelated entry.
def hidden := {changed with db := StateJournal.update changed.db assetPath (some assetRaw)}
example {files} (images : CodeMoveImage.Bundle files) :
    CodeMoveReceipt.capture files (host good) margin = CodeMoveReceipt.capture files (host hidden) margin ∧
    CodeMoveBatch.dispatch files (host good) margin = CodeMoveBatch.dispatch files (host hidden) margin := by
  apply CodeMoveFootprint.private_records images
  simp only [CodeMoveFootprint.Same,margin]
  decide +kernel
""", ROOT / "formal")

    def test_cover_point_proof_and_deletion(self):
        check_bundle(MODEL + """
open StatePrincipals (db assetProof accountProof)
def atRoot := staged blank db []
def erased : List Event := [.delete assetPath]
def restored : List Event := erased ++ [.set assetPath assetRaw]
example : accepts (commitment db) [assetProof] (journal atRoot [] cover) = true ∧
    accepts (commitment db) [accountProof] (journal atRoot [] cover) = false ∧
    accepts (commitment db) [] (journal atRoot [] cover) = false ∧
    accepts (commitment db) [assetProof,assetProof] (journal atRoot [] cover) = false ∧
    read (staged blank db erased) .cover "" = none ∧
    accepts (commitment db) [] (journal atRoot erased cover) = false ∧
    accepts (commitment db) [] (journal atRoot restored cover) = true ∧
    accepts (commitment db) [assetProof] (journal atRoot restored cover) = false := by
  decide +kernel
""", ROOT / "formal")

    def test_staged_lookup_order_and_payment(self):
        check_bundle(MODEL + """
def writes : List Event := [.set collateral assetRaw,.set vault accountRaw]
example : journal good [] margin =
      [.get collateral (some assetRaw),.get vault (some accountRaw),
       .get collateral (some assetRaw),.payment] ∧
    needed (journal good [] margin) = [collateral,vault] ∧
    needed (journal good [.set vault accountRaw] margin) = [collateral] ∧
    needed (journal good writes margin) = [] ∧
    accepts (commitment none) [] (journal good (writes ++ [.delete vault]) margin) = false ∧
    accepts (commitment none) [] (journal good (writes ++ [.delete collateral]) margin) = false :=
  by decide +kernel
variable {files : List CodePolicy.Loaded}
theorem checked (images : CodeMoveImage.Bundle files) :
    CodeMoveOpening.check files good margin (commitment none) writes [] = true := by
  rw [CodeMoveOpening.check,Bool.and_eq_true,exact_check images (by decide)]
  simp only [Supports,margin]
  decide +kernel
theorem safe : ¬ StateJournal.ConflictAt none [] := by simp [StateJournal.ConflictAt]
example (images : CodeMoveImage.Bundle files) :
    (CodeMoveReceipt.capture files (host (staged good none writes)) margin).map lookups =
      some [(33,some "spot"),(23,some "spot"),(33,some "spot")] :=
  (CodeMoveFootprint.traced images (by decide) (by decide) safe (checked images)).2
def start : Ledger.State 2 :=
  ⟨fun _ => .closed,fun _ => 9,fun _ i => if i = 0 then 9 else 0⟩
def allow : Ledger.Admit 2 := fun _ _ => true
example (images : CodeMoveImage.Bundle files) :
    (CodeMoveBatch.run files allow (host (staged good none writes)) start [margin]).map
      (fun s => (s.balance 7 0,s.balance 7 1)) = some (0,9) := by
  let paid := Ledger.commit allow start [CodeMoveJournal.recorded margin]
  have step : Ledger.step allow start (CodeMoveJournal.recorded margin) = some paid := rfl
  rw [CodeMoveOpening.paid images (by decide) (by decide) safe (checked images) step]
  rfl
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
