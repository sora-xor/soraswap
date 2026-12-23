# SPDX-License-Identifier: Apache-2.0
"""Registry and request replay at the executor boundary."""
import unittest

from lean_test_support import build_lean_modules
from test_code_seed_image import ROOT
from test_code_seed_trace import model
from check_asset_access import check_bundle


class SeedReleaseTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeSeedFailure", "SoraSwap.CodeSeedRelease",
                           "SoraSwap.CodeSeedDisclosure", "SoraSwap.SeedPostedExamples")

    def test_registry_roles(self):
        check_bundle(model() + """
open CodeSeedBlocks CodeSeedGate
def role (m : CodeSeedBlocks.Action) : AssetAccess.Entry :=
  ⟨owner ++ "." ++ m.name,(access m).1,(access m).2,.none⟩
def entries := actions.map role
#guard actions.all fun m => decide (CodeSeedImage.access entries m)
#guard authorize entries .seed (· == .assetOps) && !authorize entries .seed (· == .admin)
#guard authorize entries .permission (· == .admin) && !authorize entries .pause (· == .assetOps)
#guard authorize entries .initSeed (· == .initializer)
#guard !authorize [] .seed (fun _ => true)
#guard !authorize (role .seed :: entries) .seed (fun _ => true)
#guard [Action.main,.state,.subject,.config,.count].all fun m => authorize entries m (· == .anyone)
#guard !decide (CodeSeedImage.access [{role .seed with role := .admin}] .seed)
#guard !decide (CodeSeedImage.access [{role .seed with mutable := false}] .seed)
""", ROOT / "formal")

    def test_nested_and_direct_admission(self):
        check_bundle(model() + """
open CodeSeedRelease (replayRequest)
def entries := [Direct.pay.inv.entry]
def replay (c : SeedPosted.Manager 4) (s : SeedPosted.State 4)
    (source : MultiSigner.Call 4) (granted : Fin 4) (role : AssetAccess.Role) := do
  let (k,req) ← source.tag
  replayRequest image entries policy c s k req source.inv.auth (fun a r => a == granted && r == role)
#guard (replay manager start fund 1 .assetOps).any fun (o,l) =>
  o.staged == legs.take 2 && o.slot == 3 && o.shares == 3*unit && l.balance 10 0 == 2*unit
#guard (replay manager funded pay 1 .assetOps).any fun (o,l) =>
  o.totals.shares == 6*unit && l.balance 10 0 == 4*unit
#guard (replay manager funded pay 0 .assetOps).isNone
#guard (replay manager funded pay 1 .admin).isNone
#guard (replay manager funded denied 1 .assetOps).isNone
#guard (replay Direct.manager Direct.start Direct.pay 0 .assetOps).isSome
#guard (replay Direct.manager Direct.start Direct.pay 1 .assetOps).isNone
#guard (replay Direct.manager Direct.start fund 0 .assetOps).isNone
#guard (replay manager start Direct.pay 1 .assetOps).isNone
""", ROOT / "formal")

    def test_compiled_signed_history_theorems(self):
        check_bundle(model() + """
open CodeSeedHistory (step)
open PostedHistory (scan posted)
example (p : SignerTimeline.Population) (x : CodePolicy.Loaded) (h : CodeSeedImage.Checked x) :
    scan (step x.file policy manager) start (posted opening (history p)) = some paid ∧
    scan (step x.file policy manager) start (posted opening (history p ++ [.invoke pay])) = none := by
  rw [CodeSeedHistory.simulate h]
  exact ⟨(replay p).1,(duplicate p).2⟩
#check CodeSeedRelease.atRow
#check CodeSeedSettlement.unique
#check CodeSeedAccounting.recorded
#check CodeSeedGate.written
""", ROOT / "formal")
