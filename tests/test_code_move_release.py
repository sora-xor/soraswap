# SPDX-License-Identifier: Apache-2.0
"""Journal agreement, signed payment receipts and cross-chunk output protection."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
import test_code_move_execution as execution
from test_code_move_ledger import MODEL as LEDGER
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
IMPORTS = """
import SoraSwap.CodeMoveAttribution
import SoraSwap.PermitFunding
"""
COMMON = """
open CodeMoveJournal (Compatible recorded)
open CodeMoveReceipt (projected)
open CodeMoveRelease (Chunks display release)
open PermitFunding (people history payment)
open ClientEcho (utf8 Credentials)

def key := SigningKeys.encode .secret true (people.secret 0)
def creds (extra : List String) : Credentials := ⟨none,none,key :: extra⟩
def sentEvents := [SignerTimeline.Event.send (p := people) 0 (.browser BrowserExample.delivery)]
def codecs : ResponseTokens.Codecs := ⟨id,id,id⟩
def names (n : Nat) : CodePublicFrame.Names n :=
  ⟨fun _ => "xor",fun i => if i.val = 0 then "alice" else "vault"⟩
def frame (ss : List String) : Chunks := ss.map fun s => (true,utf8 s)
"""
MODEL = IMPORTS + LEDGER + COMMON + """
def coverHost := {host with cover := 7}
def cover : Call 2 := ⟨.cover,0,1,7,SignedFunding.unit,"unused",0⟩
def entry : AssetAccess.Entry := ⟨SignedFunding.root,true,.assetOps,.write .transfer⟩
def row : MultiSigner.Row 2 := ⟨some (0,BrowserFunding.accepted),entry,payment⟩
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000
"""


class MoveReleaseTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeMoveAttribution", "SoraSwap.PermitFunding")

    def test_journal_host_agreement(self):
        check_bundle(MODEL + """
def collateral := {call .margin 1 1 4 with asset := 7}
def perps := {call .perps 0 1 3 with quantity := 3 * 10^28}
example : recorded cover = payment := rfl
example : Compatible coverHost cover ∧ ¬ Compatible host cover ∧
    Compatible host collateral ∧ ¬ Compatible host {collateral with market := "unconfigured"} ∧
    ¬ Compatible host {collateral with market := "missing"} ∧
    ¬ Compatible host {collateral with asset := 8} ∧ Compatible host perps ∧
    ¬ Compatible host {perps with quantity := 3} ∧ ¬ Compatible host {perps with whole := -3} ∧
    ¬ Compatible host (call .seed 1 1 4) := by
  simp [Compatible,coverHost,cover,collateral,perps,call,host]
example {images} (valid : CodeMoveImage.Bundle images) :
    CodeMoveBatch.dispatch images coverHost cover = some [payment] ∧
    CodeMoveBatch.dispatch images host cover ≠ some [payment] := by
  exact ⟨(CodeMoveJournal.matches_call valid coverHost cover (by decide)).mpr
    ⟨by decide,rfl⟩,fun paid =>
      (by decide : host.cover ≠ cover.asset) ((CodeMoveJournal.matches_call valid host cover
        (by decide)).mp paid).2⟩
""", ROOT / "formal")

    def test_funding_attribution_and_protection(self):
        check_bundle(MODEL + """
open SignedFunding (start allow output)
open CodeMoveAttribution (Attributed)
def receipt := display (names 2) (projected coverHost cover)
example : receipt = frame ["cover.policy_manager.move_asset","alice","vault","46",
    "alice","vault","xor","1","0","transfer","alice","vault","xor","1","0","return"] :=
  by decide +kernel
example : MultiSigner.journal start (history entry) = [row] := rfl
example {files hash dir} {d : PostedHistory.Policy 2} {m : WriterAmounts.Model 2} {ticks}
    (images : CodeMoveImage.Bundle files) (origins : CodeOrigins.Result files m.entries hash dir)
    (functions : m.functions = AssetBindings.all)
    (review : SourceAudit.Reviewed d m ticks start (history entry))
    (directory : SharedSafety.Coherent (MultiSigner.events (history entry)))
    (secure : SharedSafety.accept d.users start (history entry) (WriterAudit.permits d) = true) :
    Attributed files d m ticks start (history entry) [] row [] :=
  CodeMoveAttribution.at_row images origins functions review directory secure rfl
example (d : PostedHistory.Policy 2) (m : WriterAmounts.Model 2) (ticks) :
    ¬ Attributed [] d m ticks start (history entry) [] row [] := by
  simp [Attributed]
example {files} (images : CodeMoveImage.Bundle files)
    (paid : CodeMoveSafety.Protected files allow start output (history entry) 0 0
      BrowserExample.delivery coverHost cover) :
    CodeRoutePublication.Safe people 0 codecs [] (receipt.map Prod.snd).flatten := by
  have published : release files allow coverHost start [cover] (display (names 2)) [] []
      codecs (creds []) (MultiSigner.events (history entry)) [] [] = some receipt := by
    rw [CodeMoveRelease.released images]
    exact ⟨rfl,by decide +kernel⟩
  exact (paid.2 _ _ _ _ _ _ _ _ published).2.1
""", ROOT / "formal")

    def test_release_checks_joined_receipts_and_surrounding_bytes(self):
        check_bundle(IMPORTS + execution.MoveExecutionTest._seed_fixture() + COMMON + """
def showRow := display (names 4)
def firstRow := showRow (projected host first)
def secondRow := showRow (projected host skipped)
def combined := frame ["head"] ++ firstRow ++ secondRow ++ frame ["tail"]
def publish (c : Credentials) (ts : List String) :=
  release [loaded] grant host start [first,skipped] showRow (frame ["head"]) (frame ["tail"])
    codecs c sentEvents [] ts
theorem rendered : CodeMoveRelease.output [loaded] grant host start [first,skipped] showRow
    (frame ["head"]) (frame ["tail"]) = some combined := by decide +kernel
theorem guard_result (c : Credentials) (ts : List String) :
    (publish c ts).isSome = PrivateCoverage.scan codecs c sentEvents [] ts combined := by
  rw [publish,release,rendered]
  cases scan : PrivateCoverage.scan codecs c sentEvents [] ts combined <;>
    simp [scan,guard]
example : publish (creds []) [] = some combined := by
  rw [publish,release,rendered]
  decide +kernel
def token := "returnlaunchpad"
def clear (xs : Chunks) := PrivateCoverage.scan codecs (creds [token]) sentEvents [] [token] xs
example : clear firstRow = true ∧ clear secondRow = true ∧
    List.IsInfix (utf8 token) ((firstRow ++ secondRow).map Prod.snd).flatten := by decide +kernel
example : [token,"headlaunchpad","alicevault","returntail"].all
    (fun t => !(publish (creds [t]) [t]).isSome) = true := by
  simp only [List.all_cons,guard_result]
  decide +kernel
example : (publish ⟨none,none,[]⟩ []).isSome = false ∧
    (publish ⟨none,none,["malformed"]⟩ []).isSome = false ∧
    (publish (creds []) ["uncovered"]).isSome = false ∧
    (publish (creds [""]) [""]).isSome = false := by
  simp only [guard_result]
  decide +kernel
-- Exposure events invalidate coverage even when the signer key is listed.
example : release [loaded] grant host start [first,skipped] showRow (frame ["head"])
    (frame ["tail"]) codecs (creds []) (.exposePassword 0 :: sentEvents) [] [] = none := by
  rw [release,rendered]
  decide +kernel
-- A synthetic encoded signer key split across adjacent chunks is also refused.
example : release [loaded] grant host start [first,skipped] showRow []
    [(true,(utf8 key).take 19),(true,(utf8 key).drop 19)]
    codecs (creds []) sentEvents [] [] = none := by decide +kernel
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
