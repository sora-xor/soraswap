# SPDX-License-Identifier: Apache-2.0
"""Exercise C10 replay on signed consecutive swaps and a denied final transfer."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_c10 as proof
from check_asset_access import check_bundle


class DlmmReplay(unittest.TestCase):
    def test_generation(self):
        for name in ("routedSwaps", "routedChild", "routedCommit", "dlmmPrograms",
                     "dlmmHistories", "dlmmRelease", "dlmmSigners", "dlmmPayout"):
            self.assertIn(name, proof.ROUTED_THEOREMS)
            self.assertIn("theorem " + name + " ", proof.ROUTED_PROOF)

    def test_consecutive(self):
        build_lean_modules("SoraSwap.CodeC10DlmmPayout", "SoraSwap.SwapContinuityExamples")
        check_bundle("""
import SoraSwap.CodeC10DlmmPayout
import SoraSwap.SwapContinuityExamples
open SoraSwap
open SwapContinuityExamples
open CodeC10DlmmReplay
open SwapHistory (turn)
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000

def denyTrader : Ledger.Admit 3 := fun _ op =>
  match op.action with
  | .transfer _ dst _ => dst != 0
  | _ => false

example : (Ledger.run denyTrader opening.ledger (route.ops.take 3)).isSome ∧
    (Ledger.run denyTrader opening.ledger route.ops).isNone := by decide +kernel

def agrees (router pool : CodeC10Policy.Loaded) (s z : SwapHistory.State 3)
    (item : SwapContinuity.Item 3) :=
  ∃ a r q, SwapContinuity.Applied (policy current) s item z a r q ∧
    let v := (policy current).venue a.ticket
    ∀ c : Context, let stock := turn v.base s.inventory
      proposal router pool v r q stock c = some item.ops ∧
      (post router pool v r q stock c market.auth s.ledger).1 = z.ledger ∧
      post router pool v r q stock c denyTrader s.ledger = (s.ledger,v.pool.active,stock)

theorem checked {router pool : CodeC10Policy.Loaded}
    (routes : CodeC10RouteTable.Verified router.file) (image : CodeC10Pool.Checked pool)
    {s z : SwapHistory.State 3} {item : SwapContinuity.Item 3}
    (valid : SwapHistory.Sound market s)
    (run : SwapContinuity.step (policy current) s item = some z)
    (denied : Ledger.run denyTrader s.ledger item.ops = none) :
    agrees router pool s z item := by
  obtain ⟨a,r,q,ok⟩ := SwapContinuity.applied valid run
  have index := ok.fresh.valid valid
  have stock := SwapHistory.inventory valid ok.fresh.market.snapshot
  refine ⟨a,r,q,ok,?_⟩
  intro v c
  obtain ⟨ops,paid⟩ := computed routes image ok.quote index stock (auth := market.auth) (s := s.ledger) (z := z.ledger)
    (by rw [ok.ordered]; exact ok.ledger) c
  exact ⟨ops.trans (congrArg some ok.ordered),congrArg Prod.fst paid,
    refused routes image ok.quote index stock (by rw [ok.ordered]; exact denied) c⟩

example {router pool : CodeC10Policy.Loaded}
    (routes : CodeC10RouteTable.Verified router.file) (image : CodeC10Pool.Checked pool) :
    agrees router pool opening middle route ∧ agrees router pool middle finish swap := by
  obtain ⟨_,_,_,ok⟩ := SwapContinuity.applied sound (first current)
  have next := ok.extend sound .first
  exact ⟨checked routes image sound (first current) rfl,
    checked routes image (SwapHistory.preserved sound next).1 second rfl⟩

example (names : CodeC10DlmmLayout.Names) (manager : LiquidityPosted.Manager 3)
    (s : LiquidityPosted.State 3) (root : StateRoot.Word) (c : ResponseTokens.Codecs)
    (keys : ClientEcho.Credentials) {p : SignerTimeline.Population}
    (es : List (SignerTimeline.Event p)) (idle : List Nat) (texts : List String)
    (req : CodeC10DlmmRelease.Request) (m : CodeC10Region.Memory) :
    CodeC10DlmmRelease.check names manager s root [] [] [] [] c keys es idle texts req m =
      none := by
  simp [CodeC10DlmmRelease.check,CodeC10DlmmWitness.replay,
    CodeC10DlmmSequence.verify,DlmmVerify.scan,guard]

section Quantity
open CodeC10DlmmPayout
variable (names : CodeC10DlmmLayout.Names) (manager : LiquidityPosted.Manager 3)
    (s : LiquidityPosted.State 3) (tag : StateRoot.Word) (c : ResponseTokens.Codecs)
    (keys : ClientEcho.Credentials) {p : SignerTimeline.Population}
    (es : List (SignerTimeline.Event p)) (idle : List Nat) (texts : List String)
    (src : CodeC10ReturnAccess.Source) (req : CodeC10DlmmRelease.Request)
    (m : CodeC10Region.Memory)

example : check names manager s tag [] [] [] [] c keys es idle texts src req m = none := by
  simp [check,DlmmVerify.scan]

example (fs : List CodeC10DlmmWitness.Evidence) (bs : List CodeC10DlmmSequence.Bundle)
    (ks : List StateCell.Codec) (os : List (DlmmVerify.Observation 3))
    {z rs row codec side amount minimum full wrong packet}
    (seen : DlmmVerify.scan manager s os = some (z,rs))
    (hit : rs[req.index]? = some row) (found : ks[req.index]? = some codec)
    (shape : row.terms = .swap side amount minimum full)
    (read : CodeC10PoolRead.read codec src req.ctx
      (CodePoolBundle.root (CodeC10DlmmRelease.method side full))
      req.bank m req.fuel = some (wrong,packet))
    (different : wrong ≠ row.result) :
    check names manager s tag fs bs ks os c keys es idle texts src req m = none := by
  apply mismatch seen hit found shape
  intro bytes eq
  exact different (Prod.mk.inj (Option.some.inj (read.symm.trans eq))).1
end Quantity
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
