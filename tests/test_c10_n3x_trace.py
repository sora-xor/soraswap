# SPDX-License-Identifier: Apache-2.0
"""Kernel checks for N3x caller histories, packet recovery and disclosure."""
import os
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import c10_header
from check_asset_access import check_bundle, theorem_audit


class N3xDisclosure(unittest.TestCase):
    def test_reconstruction(self):
        build_lean_modules("SoraSwap.CodeC10N3xPublicLog", "SoraSwap.N3xIntentExamples")
        source = r"""
import Lean
import SoraSwap.CodeC10N3xPublicLog
import SoraSwap.N3xIntentExamples
open SoraSwap CodeC10N3xPublicLog
open N3xIntentExamples (opening mintedPlan burnedPlan paidPlan paidLedger)
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def names : CodePublicFrame.Names 3 :=
  ⟨fun a => a.repr,fun i => i.val.repr⟩
def reader : CodePublicFrame.Reader 3 :=
  ⟨fun s => [("10",10),("11",11),("12",12),("13",13)].lookup s,
   fun s => [("0",0),("1",1),("2",2)].lookup s⟩

def operations := mintedPlan.ops ++ burnedPlan.ops ++ paidPlan.ops
def packets := operations.map (CodeC10N3xDisclosure.packet names "scope")

theorem readAll :
    packets.length = 11 ∧ packets.map publication = packets.map frame ∧
    CodePublicLog.decode reader (packets.map frame) = some operations ∧
    CodePublicLog.decode {reader with asset := fun _ => none} (packets.map frame) = none := by
  decide +kernel

theorem replayAll :
    CodePublicLog.reconstruct reader opening (packets.map publication) = some paidLedger := by
  rw [readAll.2.1,CodePublicLog.reconstruct,readAll.2.2.1]
  rfl

theorem fractional :
    let op : Ledger.Op 3 := ⟨10,.transfer 0 2 (10^27+7)⟩
    let p := CodeC10N3xDisclosure.packet names "scope" op
    CodePublicFrame.recover reader (frame p) = some op ∧
    CodePublicFrame.recover reader (.transfer,some ["0","2","10","0.10","scope"]) = none := by
  decide +kernel
"""
        check_bundle(source + theorem_audit(("readAll", "replayAll", "fractional")), ROOT / "formal")

    def test_packet_history(self):
        build_lean_modules("SoraSwap.CodeC10N3xDisclosure")
        source = r"""
import Lean
import SoraSwap.CodeC10N3xDisclosure
open SoraSwap SoraSwap.CodeC10N3xDisclosure
open SoraSwap.CodeC10Privacy (Packet chunks stream)
open SoraSwap.ClientEcho (utf8)
open SoraSwap.SignerTimeline (Population)
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def names : CodePublicFrame.Names 2 :=
  ⟨fun _ => "Q",fun i => if i = 0 then "A" else "β"⟩
def issue : Ledger.Op 2 := ⟨10,.mint 0 (10^28)⟩
def redeem : Ledger.Op 2 := ⟨10,.burn 1 (2*10^28)⟩
def firstCall := [packet names "" issue]
def nextCall := [packet names "" redeem]
def plan := firstCall ++ nextCall
def codec : ResponseTokens.Codecs := ⟨id,id,id⟩
def inputs (t : String) : ClientEcho.Credentials := ⟨none,none,[t]⟩
def allowed (p : Population) (t : String) :=
  approve codec (inputs t) (p := p) [] [] [t]

-- A mismatch of opcodes or a missing observation invalidates the list.
-- Matching opcodes retain the two channels even if their fields differ.
theorem pairing :
    let good := CodeC10N3xBatch.expectedPair names "" issue
    let wrong : Option Pair := some ((.mint,some ["a"]),(.burn,some ["b"]))
    combine none = none ∧
    combine (some ((.mint,none),(.mint,some ["a"]))) = none ∧
    combine (some ((.mint,some ["a"]),(.mint,none))) = none ∧
    combine (some ((.mint,some ["a"]),(.mint,some ["b"]))) =
      some (.mint,some (["a"],["b"])) ∧
    [good,wrong,good].mapM combine = none ∧
    [good,CodeC10N3xBatch.expectedPair names "" redeem].mapM combine = some plan := by
  decide +kernel

theorem channelOrder :
    stream .publication plan = utf8 "AQ1βQ2" ∧
    stream .frame plan = stream .publication plan ∧
    stream .combined plan = utf8 "AQ1AQ1βQ2βQ2" := by
  decide +kernel

-- No signer events or real credentials are needed. The two calls
-- separately pass, but the rendered quantity and next actor join.
theorem acrossCalls (p : Population) :
    allowed p "1β" firstCall = true ∧ allowed p "1β" nextCall = true ∧
    allowed p "1β" plan = false ∧ allowed p "quiet" plan = true ∧
    approve codec ⟨none,none,[]⟩ (p := p) [] [] ["quiet"] plan = false := by
  simp only [allowed,approve,CodeC10Prefixes.approve,PrivateCoverage.ready,List.all_nil]
  decide +kernel

-- Only the combined channel joins the end of publication to the frame.
theorem acrossChannels (p : Population) :
    let clean := CodeC10Prefixes.read codec (inputs "1A") CodeC10Scan.start
    clean (chunks .publication firstCall) = true ∧
    clean (chunks .frame firstCall) = true ∧
    clean (chunks .combined firstCall) = false ∧ allowed p "1A" firstCall = false := by
  simp only [allowed,approve,CodeC10Prefixes.approve,PrivateCoverage.ready,List.all_nil]
  decide +kernel

-- A cut before the final n leaves a literal backslash after decoded a.
-- A scan limited to complete channels accepts this synthetic scope.
def interrupted := [packet names "\\u0061\\n" ⟨10,.transfer 0 1 (10^28)⟩]
theorem cutEscape (p : Population) :
    CodeC10Readback.channels codec (inputs "a\\") (fun ch => chunks ch interrupted) = true ∧
    allowed p "a\\" interrupted = false := by
  simp only [allowed,approve,CodeC10Prefixes.approve,PrivateCoverage.ready,List.all_nil]
  decide +kernel

theorem protectedCut (p : Population) :
    Safe codec (p := p) [] [] ["quiet"] (utf8 "AQ1β") := by
  exact protectedPrefix (acrossCalls p).2.2.2.1 .frame
    (show List.IsPrefix (utf8 "AQ1β") (stream .frame plan) from ⟨utf8 "Q2",rfl⟩)
"""
        names = ("pairing", "channelOrder", "acrossCalls", "acrossChannels", "cutEscape", "protectedCut")
        check_bundle(source + theorem_audit(names), ROOT / "formal")


@unittest.skipUnless(os.environ.get("SORASWAP_C10_ARTIFACTS"), "requires current C10 artifacts")
class N3xTrace(unittest.TestCase):
    def check_cases(self, part, changes, examples=()):
        module = "SoraSwap.CodeC10N3x" + part
        build_lean_modules(module)
        raw = (Path(os.environ["SORASWAP_C10_ARTIFACTS"]) / "n3x/n3x_hub.to").read_bytes()
        _, offset, _ = c10_header.parse(raw)
        source = f"""
import Lean
import {module}
open SoraSwap
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000
set_option Elab.async false

def original : CodeC10Image.File := ⟨"n3x.n3x_hub",{len(raw)},0x{raw[::-1].hex()},{offset}⟩
def word (pc : Nat) := CodeFlow.fetch (CodeC10Image.text original) pc
def change (pc w : Nat) : CodeC10Image.File :=
  let shift := 8 * original.offset + 32 * pc
  {{original with raw := (original.raw - (word pc <<< shift)) + (w <<< shift)}}

theorem completeImage : {module}.check original = true := by decide +kernel
"""
        names = ["completeImage"]
        for name, pc, old, new in changes:
            self.assertNotEqual(old, new)
            source += f"""
theorem {name} :
    word {pc} = {old:#x} ∧
    {module}.check (change {pc} {new:#x}) = false := by decide +kernel
"""
            names.append(name)
        for name, statement in examples:
            source += f"theorem {name} : {statement} := by decide +kernel\n"
            names.append(name)
        check_bundle(source + theorem_audit(tuple(names)), ROOT / "formal")

    def test_guards(self):
        self.check_cases("Guards", (
            ("wrongRegister", 930, 0x20560000, 0x20564000),
            ("wrongZeroLiteral", 710, 0x3458000F, 0x3458000E),
            ("nonStrictComparison", 313, 0x6001014E, 0x6001014F),
            ("invertedBranch", 352, 0x40500023, 0x41500023),
            ("wrongDestination", 1009, 0x40500023, 0x40500022),
            ("wrongSumService", 276, 0x60010143, 0x60010142),
            ("repeatedFeeReserve", 657, 0x3450001B, 0x3450001A),
            ("invertedAssertion", 926, 0x40300004, 0x41300004),
        ))

    def test_trace(self):
        # Keep the instructions decodable, including the jump past a writer.
        self.check_cases("Trace", (
            ("skippedWrite", 348, 0x6000002C, 0x46000001),
            ("hiddenService", 1979, 0x30BEC008, 0x6000002C),
            ("divertedBranch", 750, 0x40500023, 0x40500022),
            ("brokenReturn", 1241, 0x48004000, 0x49000000),
        ), (
            ("failedAssertion", "CodeC10N3xTrace.forecast (fun _ => false) 234 = ([],false)"),
            ("emptyFees", "CodeC10N3xTrace.forecast (fun _ => true) 616 = ([],true)"),
            ("mixedDeposit", "CodeC10N3xTrace.forecast (fun k => k == 926 || k == 971) 838 = "
                             "([(967,0x2c),(1043,0x2c),(1063,0x22)],true)"),
        ))

    def test_caller(self):
        # Constant register values keep the control edges but remove
        # required alternatives from the symbolic walk.
        self.check_cases("Caller", (
            ("unreachableAssertionSuccess", 286, 0x23C58001, 0x20C00001),
            ("unreachableFirstPayment", 313, 0x6001014E, 0x20500000),
            ("unreachableSecondSkip", 749, 0x6001014E, 0x20500001),
            ("wrongReturn", 615, 0x48004000, 0x49000000),
        ), (
            ("allMasks", "CodeC10N3xCaller.masks.length = 24"),
            ("mixedLegs", "let xs := CodeC10N3xCaller.path ⟨.deposit,false,true,false⟩; "
                          "967 ∈ xs ∧ 1005 ∉ xs ∧ 1043 ∈ xs ∧ 1063 ∈ xs"),
        ))

    def test_return(self):
        self.check_cases("Return", (
            ("haltInMintHelper", 1965, 0x310FC000, 0x49000000),
            ("panicInRedemptionHelper", 2652, 0x310FC000, 0x60000004),
            # The mint helper calls the fee calculation at 1242.
            ("haltInNestedHelper", 1243, 0x310FC000, 0x49000000),
            # A hidden address one word beyond the checked mint entry.
            ("unknownTarget", 889, 0x46080433, 0x46080434),
        ))
