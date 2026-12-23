# SPDX-License-Identifier: Apache-2.0
"""Compiled executor transcripts, early exits and proposed effects."""
import unittest

from lean_test_support import build_lean_modules
from test_code_seed_image import HAS_CURRENT, ROOT, _seed, _table, _words, current
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeSeedFailure
import SoraSwap.CodeSeedRelease
import SoraSwap.CodeSeedDisclosure
import SoraSwap.SeedPostedExamples
open SoraSwap SeedPostedExamples
open CodeSeedGuards (inspect)
open CodeSeedRules (seedInput)
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
"""


def model():
    return MODEL + f"def image : CodeImage.File := {_seed(_table(), _words())}\n"


def current_model():
    imports = "import SoraSwap.CodeC10SeedLedger\nimport SoraSwap.CodeC10SeedABI\n"
    return imports + MODEL + f"def image : CodeImage.File := {current()}\n" + """
theorem program : CodeC10SeedProgram.check image = true := by decide +kernel
theorem abi : CodeC10SeedABI.check image = true := by decide +kernel
example : CodeC10SeedABI.Verified image := CodeC10SeedABI.verified abi
"""


class SeedTraceTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeSeedFailure", "SoraSwap.CodeSeedRelease",
                           "SoraSwap.CodeSeedDisclosure", "SoraSwap.SeedPostedExamples",
                           "SoraSwap.CodeC10SeedABI", "SoraSwap.CodeC10SeedLedger")

    @unittest.skipUnless(HAS_CURRENT, "no retained C10 executor or pool")
    def test_every_retained_frame(self):
        check_bundle(current_model() + """
open CodeSeedMachine CodeSeedDecode
example (p : Path) : CodeC10SeedMachine.interpret image p = some (CodeSeedSpec.spec p) :=
  CodeC10SeedTrace.image program p
example (i : CodeSeedGuards.Input) : CodeC10SeedReplay.decode image i = expected (CodeSeedGuards.select i) :=
  CodeC10SeedReplay.decoded program i
def paths : List Path := [
  .subject,
  .config,
  .count,
  .state,
  .main,
  .move none,
  .ownerCheck true,
  .move (some true),
  .permission none true,
  .permission (some true) true,
  .permission (some false) true,
  .ownerCheck false,
  .move (some false),
  .permission none false,
  .permission (some true) false,
  .permission (some false) false,
  .initSeed .assets,
  .initSeed .subjectOwner,
  .initSeed .factoryOwner,
  .initSeed .factorySubject,
  .initSeed .guardianOwner,
  .initSeed .guardianSubject,
  .initSeed .guardianFactory,
  .initSeed .valid,
  .seed .paused,
  .seed .authority,
  .seed .base,
  .seed .quote,
  .seed .shares,
  .seed .valid,
  .pause .invalid,
  .pause .resume,
  .pause .owner,
  .pause .guardian,
  .pause .denied]
#guard paths.length == 35 && decide paths.Nodup
#guard paths.all fun p =>
  let r := CodeC10SeedMachine.interpret image p
  r == some (CodeSeedSpec.spec p) &&
    r.bind (CodeSeedDecode.parse p.frame) == expected p
""", ROOT / "formal")

    @unittest.skipUnless(HAS_CURRENT, "no retained C10 executor or pool")
    def test_c10_changes_and_missing_host_answers(self):
        check_bundle(current_model() + """
open CodeC10SeedABI (importsOK errorLiteral)
def toggleByte (off : Nat) : CodeImage.File := {image with raw := image.raw ^^^ (1 <<< (8*off))}
def altered (index : Nat) := toggleByte (CodeC10Literals.finish image index - 1)
example : importsOK (altered 27) = false := by decide +kernel
example : importsOK (altered 32) = false := by decide +kernel
example : ¬ errorLiteral (altered 2) := by decide +kernel
example : ¬ CodeC10Literals.mapName (altered 31) 31 "CanTransferAsset" := by decide +kernel
example : CodeC10Literals.scalar (altered 28) 28 ≠ some 2 := by decide +kernel
example : ¬ CodeC10Literals.numeric (altered 19) 19 ⟨.quantity,0,0⟩ := by decide +kernel
example : ¬ CodeC10Literals.stateKey (altered 4) 4 "PoolContract" := by decide +kernel

open CodeC10SeedProgram (check load)
def alter (pc : Nat) := {image with raw := image.raw ^^^ (1 <<< (8*image.offset + 32*pc))}
#guard [0,475,501,519,542,631,677,681,857,991].all fun pc => !check (alter pc)
#guard !check {image with size := image.size - 4}
#guard [569,591,602,806,689].all fun pc =>
  (CodeC10SeedMachine.invoke (load image) (.root .seed) false (fun e =>
    if CodeSeedGuards.asks e = some pc then none else CodeSeedMachine.answer (.seed .valid) e)).isNone
""", ROOT / "formal")

    def test_abort_before_and_after_pool(self):
        check_bundle(model() + """
open CodeSeedFailure CodeSeedDecode
def trial (pause : Bool) (actor : Fin 4) (a b s : Nat) :=
  let input := seedInput pause 1 actor a b s
  ((inspect image input).map effects,decode image input)
#guard trial true 0 0 0 0 == (some (failed 5),none)
#guard trial false 2 0 0 0 == (some (failed 7),none)
#guard trial false 1 0 4 5 == (some (failed 8),none)
#guard trial false 1 4 0 5 == (some (failed 8),none)
#guard trial false 1 4 3 0 == (some late,none)
#guard trial false 1 4 3 5 == (some (shape .seed),some .seed)
#guard (inspect image (seedInput false (1 : Fin 4) 1 4 3 0)).any fun r =>
  r.log.contains (.test 689 0x1014e (.out 685) (.lit 19)) && !(r.log.any fun e =>
    match e with | .write .. => true | _ => false)
""", ROOT / "formal")

    def test_altered_logs_and_unavailable_host(self):
        check_bundle(model() + """
open CodeSeedMachine CodeSeedSpec CodeSeedBlocks
def okSeed := spec (.seed .valid)
def changed (f : Event → Event) := {okSeed with log := okSeed.log.map f}
def wrong : List Result := [
  changed (fun | .test 591 op a b => .test 591 op b a | e => e),
  changed (fun | .nested pc a b _ off => .nested pc a b [.quoteQty,.baseQty] off | e => e),
  changed (fun | .call 639 f _ => .call 639 f [.field 11,.field 10,.field 8,.baseQty] | e => e),
  changed (fun | .write 23 _ => .write 23 (.encoded 20 .baseQty) | e => e),
  {okSeed with final := .returned [.baseQty]},
  {okSeed with log := okSeed.log.reverse},
  {okSeed with log := okSeed.log ++ [.publish .authority]}]
#guard wrong.all fun r => (CodeSeedDecode.parse (.root .seed) r).isNone
#guard [569,591,602,806,689].all fun pc =>
  (CodeSeedMachine.invoke (load image) (.root .seed) false (fun e =>
    if CodeSeedGuards.asks e = some pc then none else answer (.seed .valid) e)).isNone
""", ROOT / "formal")

    def test_instruction_substitutions(self):
        check_bundle(model() + """
open CodeSeedMachine
def erase (pc : Nat) := {image with raw := image.raw ^^^ (255 <<< (8*image.offset+32*pc+24))}
#guard [569,591,602,806,639,666,685,689].all fun pc =>
  (CodeSeedDecode.decode (erase pc) (seedInput false (1 : Fin 4) 1 2 3 7)).isNone
#guard [480,526,508].all fun pc =>
  (CodeSeedRules.move (erase pc) (1 : Fin 4) 2 10 7).isNone
""", ROOT / "formal")
