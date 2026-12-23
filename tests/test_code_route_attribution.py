# SPDX-License-Identifier: Apache-2.0
"""Signed history indices, sparse opening state and routed payment attribution."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeRouteAttribution
import SoraSwap.CodeRouteExamples
open SoraSwap
open SoraSwap.CodeRouteExamples (history entry)
open SoraSwap.CodeRouteRecord (atID)
open SoraSwap.CodeRouteMirror (readRow Snapshot words)
open SoraSwap.CodeRouteInterval (Inside Fresh lookup)
open SoraSwap.CodeRouteAttribution (Origin Audited)
open SoraSwap.SwapContinuityExamples (opening middle)
open SoraSwap.SwapPostedExamples (router directCall calls)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

variable {x : CodePolicy.Loaded} {hash : CodeTargets.Hash} {dir : CodeTargets.Directory}
variable (image : CodeRouteBundle.Checked x hash dir)
include image
"""


class CodeRouteAttributionTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeRouteAttribution", "SoraSwap.CodeRouteExamples")

    def test_old_and_out_of_range_rows(self):
        check_bundle(MODEL + """
-- The opening head is 41. A stale trader at 44 is readable before and
-- after writes to 42 and 43. A successful reply alone cannot date a row.
def stale : Snapshot := {history with
  present := fun cell => decide (cell = atID 21 44)
  negative := fun _ _ => some 9}

omit image in
example : ¬ Fresh stale := by
  intro clean
  have empty := clean 44 (by decide +kernel)
  change some 713 = (none : Option Nat) at empty
  cases empty

theorem beyond : lookup x stale [entry,entry] 44 =
    some (.returned [713,0,0,0,0,0]) := by
  rw [CodeRouteInterval.frame image _ _ _ (by unfold Inside; decide +kernel),
    image.mirrors.bound.exact]
  rfl

example : lookup x stale [entry,entry] (-1) = some (.returned [9,9,9,9,9,9]) := by
  rw [CodeRouteInterval.frame image _ _ _ (by unfold Inside; decide +kernel),
    image.mirrors.bound.exact]
  rfl

example : lookup x stale [entry,entry] 41 = some (.abort 14) := by
  rw [CodeRouteInterval.frame image _ _ _ (by unfold Inside; decide +kernel)]
  exact (image.mirrors.bound.missing stale _).mpr rfl
""", ROOT / "formal")

    def test_repeated_values_have_distinct_indices(self):
        check_bundle(MODEL + """
omit image in
theorem clean : Fresh history := by
  intro id above
  cases id with
  | ofNat => rfl
  | negSucc k =>
    have neg : Int.negSucc k < 0 := by simp
    exact False.elim ((Int.not_lt.mpr (Int.natCast_nonneg _)) (Int.lt_trans above neg))

example : lookup x history [entry,entry] 42 = some (.returned (words entry)) :=
  image.mirrors.bound.readBack image.history history [] [entry] entry

example : lookup x history [entry,entry] 43 = some (.returned (words entry)) :=
  image.mirrors.bound.readBack image.history history [entry] [] entry

example : ¬ ∃ fields, lookup x history [entry,entry] 44 = some (.returned fields) := by
  rw [CodeRouteInterval.freshRead image clean _ _ (by decide +kernel)]
  unfold Inside
  decide +kernel
""", ROOT / "formal")

    def test_excluded_calls_and_credit(self):
        check_bundle(MODEL + """
-- This synthetic series has one routed payment, one failure, one direct swap.
example (p : SignerTimeline.Population) :
    (CodeRoutePosted.result x SwapPostedExamples.book SwapPostedExamples.pool
      (fun _ => 7331) history opening (calls p)).bind (CodeRouteMirror.readHead x.file)
      = some [42] := by
  have scan := (SwapPostedExamples.accepted p).1
  rw [CodeRoutePosted.counter image _ _ SwapContinuityExamples.sound scan,
    (SwapPostedExamples.rolled_back p).2.2]
  rfl

example (p : SignerTimeline.Population) (h : CodeRouteAttribution.History p 3)
    (ok : Audited h) (base : h.base = history) (steps : h.steps = calls p)
    (start : h.start = opening) :
    ∃ source, Origin x h 42 source ∧ source.call = router ∧ source.settled = middle.ledger ∧
      ∀ other, Origin x h 42 other → other = source := by
  have span : Inside h.base (CodeRouteAttribution.count h) 42 := by
    rw [CodeRouteAttribution.count,steps,start,(SwapPostedExamples.rolled_back p).2.2,base]
    unfold Inside
    decide +kernel
  obtain ⟨s,proof⟩ := CodeRouteAttribution.origin image ok span
  have idx : (PostedHistory.posted h.start.ledger s.before).countP CodeRoutePosted.routed = 0 := by
    have pos := proof.index
    rw [base,show history.state CodeRouteRecord.head = 41 from rfl] at pos
    omega
  obtain ⟨_,_,_,_,settled,_⟩ := SwapContinuity.step_iff.mp
    (SwapContinuityExamples.first SwapContinuityExamples.current)
  have ran : Ledger.run router.inv.auth (MultiSigner.ledger h.start.ledger ([] : List
      (MultiSigner.Step p 3))) router.inv.ops = some middle.ledger := by rw [start]; exact settled
  obtain ⟨_,call,_,paid,_⟩ := CodeRouteOrigin.unique proof.split proof.ran proof.active
    proof.name proof.via idx (l' := []) (r' := [.invoke SwapPostedExamples.denied,.invoke directCall])
    (route' := .router) steps ran (by simp [router,SwapPostedExamples.call,
      SwapContinuityExamples.route,Flows.route]) rfl rfl rfl
  exact ⟨s,proof,call,paid,fun _ other => other.unique proof⟩
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
