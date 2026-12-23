# SPDX-License-Identifier: Apache-2.0
"""Public volume recovery and pre-abort host observations."""
import unittest

from lean_test_support import build_lean_modules
from test_code_seed_image import HAS_CURRENT, ROOT
from test_code_seed_trace import current_model, model
from check_asset_access import check_bundle


class SeedDisclosureTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeSeedFailure", "SoraSwap.CodeSeedRelease",
                           "SoraSwap.CodeSeedDisclosure", "SoraSwap.SeedPostedExamples",
                           "SoraSwap.CodeC10SeedObserver")

    def test_snapshot_delta(self):
        check_bundle(model() + """
open CodeSeedAdmin (Store)
def snap (s : SeedPosted.State 4) : Store 4 :=
  ⟨⟨0,3,2,1,[1,2,3],10,20⟩,true,false,s.totals,s.slot⟩
def diff (s t : SeedPosted.State 4) :=
  CodeSeedDisclosure.compare image (snap s) (snap t) 0 3
#guard diff start funded == some ⟨1,unit,2*unit,3*unit,3⟩
#guard diff funded paid == some ⟨1,unit,2*unit,3*unit,3⟩
#guard diff start paid == some ⟨2,2*unit,4*unit,6*unit,3⟩
#guard diff paid paid == some ⟨0,0,0,0,3⟩
#guard (diff paid funded).isNone
#guard (diff start {paid with slot := 1}).isNone
#guard (diff funded {paid with totals := {paid.totals with quote := 0}}).isNone
#guard (CodeSeedDisclosure.difference (n := 4) [] []).isNone
""", ROOT / "formal")

    def test_comparison_and_transfer_host_inputs(self):
        check_bundle(model() + """
open CodeSeedMachine
def seen (i : CodeSeedGuards.Input) :=
  (inspect image i).map fun r => r.log.filterMap (fun e =>
    match e with | .publish v => some v | _ => none)
#guard seen (seedInput true (1 : Fin 4) 0 0 0 0) == some [.lit 2]
#guard seen (seedInput false (1 : Fin 4) 0 1 2 3) == some [.field 11,.authority,.lit 2]
#guard seen (CodeSeedRules.payment (1 : Fin 4) 2 0) == some []
#guard seen (CodeSeedRules.payment (1 : Fin 4) 1 5) == some [.src,.dst]
#guard seen (CodeSeedRules.payment (1 : Fin 4) 2 5) ==
  some [.src,.dst,.src,.dst,.asset,.qty,.raw 0]
""", ROOT / "formal")

    @unittest.skipUnless(HAS_CURRENT, "no retained C10 executor or pool")
    def test_current_visibility_and_permission(self):
        check_bundle("""
import SoraSwap.CodeC10SeedObserver
""" + current_model() + """
open CodeSeedAdmin (Store Host Book Call storage)
open CodeC10SeedAdmin (commit deploy)
open CodeC10SeedDisclosure (read)
def snapshot (s : SeedPosted.State 4) : Store 4 :=
  ⟨⟨0,3,2,1,[1,2,3],10,20⟩,true,false,s.totals,s.slot⟩
def setup := (snapshot start).config
#guard (deploy image setup none).any (fun s => s.initialized && s.paused)
#guard (deploy image setup (some (snapshot paid))).isNone
#guard (deploy image {setup with factory := setup.executor} none).isNone
#guard (CodeSeedViews.recover (fun v =>
  (read image (snapshot paid) 2 v).map CodeSeedViews.Reply.values)).any fun (s,i) =>
  storage s == storage (snapshot paid) && i == 2
#guard CodeC10SeedDisclosure.compare image (snapshot funded) (snapshot paid) 0 3 ==
  some ⟨1,unit,2*unit,3*unit,3⟩
def managerHost (actor : Fin 4) : Host 4 Nat :=
  ⟨actor,true,fun k => if k = 0 then none else some "CanTransferAsset",
    fun data => if data = setup.pool then some 1 else none⟩
def baseBook : Book 4 Nat := ⟨snapshot paid,fun _ _ => false⟩
def change (who : Fin 4) (key : Nat) (allowed : Bool) : Call 4 Nat :=
  ⟨managerHost who,.permission key true,allowed⟩
def actions := [change 3 3 true,change 0 2 true,change 0 4 false,change 0 0 true]
def changed := actions.foldl (commit image) baseBook
#guard storage changed.store == storage baseBook.store && changed.granted 1 2 &&
  !(changed.granted 1 3 || changed.granted 1 4 || changed.granted 1 0 || changed.granted 2 2)
def pausedBook := commit image changed ⟨managerHost 3,.pause 1,true⟩
#guard pausedBook.store.paused && (commit image pausedBook ⟨managerHost 3,.pause 0,true⟩).store.paused
#guard !(commit image pausedBook ⟨managerHost 0,.pause 0,true⟩).store.paused
def stopCall : Call 4 Nat := ⟨managerHost 3,.pause 1,true⟩
def visibleRounds := [actions,[stopCall,change 0 2 false],[change 0 4 true]]
def baseline : List (List (Call 4 Nat)) := [[],[stopCall],[]]
def observe (xs : List (List (Call 4 Nat))) :=
  CodeC10SeedObserver.observe image 2 (fun seen =>
    if seen.length % 2 == 0 then some .config else some .state) 2 baseBook [] xs
#guard (observe visibleRounds).any (fun seen => seen.length == 6)
#guard observe visibleRounds == observe baseline && observe baseline != observe [[],[],[]]
example (choose : CodeSeedViews.Choose 4) (fuel : Nat) :
    CodeC10SeedObserver.observe image 2 choose fuel baseBook [] visibleRounds =
      CodeC10SeedObserver.observe image 2 choose fuel baseBook [] baseline :=
  CodeC10SeedObserver.privacy program program baseBook baseBook visibleRounds baseline rfl rfl 2 choose fuel []
#guard (CodeC10SeedReplay.inspect image (seedInput false (1 : Fin 4) 1 unit unit 0)).map
  CodeSeedDecode.effects == some CodeSeedFailure.late
""", ROOT / "formal")
