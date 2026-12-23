# SPDX-License-Identifier: Apache-2.0
"""Signer independence and disclosure across synthetic pool output boundaries."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodePoolDisclosure
import SoraSwap.PermitFunding
open SoraSwap SoraSwap.CodePoolPrivacy
open SoraSwap.PermitFunding (people)
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option Elab.async false

def key := SigningKeys.encode .secret true (people.secret 0)
def grant (ts : List String) : ClientEcho.Credentials := ⟨none,none,key :: ts⟩
def names : CodePublicFrame.Names 2 := ⟨fun _ => "xor",fun i => if i = 0 then "alice" else "vault"⟩
def ops : List (Ledger.Op 2) := [⟨10,.transfer 0 1 (300 * 10^28)⟩,⟨11,.transfer 1 0 (278 * 10^28)⟩]
def parts (before after : String) :=
  [(true,ClientEcho.utf8 before)] ++ chunks names "unit" true ops
    [⟨7,198 * 10^28,141 * 10^28,63 * 10^28⟩] (278 * 10^28) ++ [(true,ClientEcho.utf8 after)]
def check (c : ClientEcho.Credentials) (idle : List Nat) (ts : List String) (l r : String) :=
  PrivateCoverage.scan ⟨id,id,id⟩ c
    [SignerTimeline.Event.send (p := people) 0 (.browser BrowserExample.delivery)]
    idle ts (parts l r)
def crosses (token : String) :=
  !(parts "head" "tail").any (fun c => decide (List.IsInfix (ClientEcho.utf8 token) c.2))
    && !check (grant [token]) [] [token] "head" "tail"
"""


class PoolPrivacyTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodePoolDisclosure", "SoraSwap.CodePoolIsolation",
                           "SoraSwap.PermitFunding")

    def test_signer_independence(self):
        check_bundle(MODEL + """
example {x y : CodePolicy.Loaded} (left : CodePoolBundle.Checked x) (right : CodePoolBundle.Checked y)
    {v : SwapIntent.Venue 2} {a b : CodeQuoteEval.Inputs}
    (first : CodePoolExecution.Snapshot v a 0) (second : CodePoolExecution.Snapshot v b 0) :
    CodePoolLedger.prepare x.file a v (fun _ => 23) 300 215 false =
      CodePoolLedger.prepare y.file b v (fun _ => 42) 300 215 false ∧
    CodePoolEval.view x.file a (CodePoolWalk.planner x.file a v.pool (fun _ => 23)) 300 (-1) 215 true =
      CodePoolEval.view y.file b (CodePoolWalk.planner y.file b v.pool (fun _ => 42)) 300 (-1) 215 true :=
  ⟨independent left right first second _ _ _ _ _,quotes (v := v) left right first.links _ _ _ _ _ _ _ _⟩
""", ROOT / "formal")

    def test_fill_heap_to_scanned_fields(self):
        check_bundle(MODEL + """
def changes : FillRoute.Changes 2 := ⟨300 * 10^28,278 * 10^28,fun _ => none,ops⟩
def memory := FillHeap.publish 4096 (FillHeap.init 4096 (fun _ => .unused))
  [⟨7,198 * 10^28,141 * 10^28,63 * 10^28⟩]
def capture (ptr : FillHeap.Word) (draft : Option (FillRoute.Changes 2)) := do
  let heap ← memory
  let fields ← CodePoolDisclosure.read names "unit" true heap
    (fun r => if r = 6 then ptr else .unused) draft
  return [(true,ClientEcho.utf8 "head")] ++ fields ++ [(true,ClientEcho.utf8 "tail")]
example : capture (.raw 4096) (some changes) = some (parts "head" "tail") := by decide +kernel
example : capture (.raw 4096) none = none := by decide +kernel
example : capture .unused (some changes) = none := by decide +kernel
example : capture (.raw 4096) (some {changes with ops := ops.reverse}) ≠
    some (parts "head" "tail") := by decide +kernel
""", ROOT / "formal")

    def test_fee_frame_and_payment_continuation(self):
        check_bundle("""
import SoraSwap.CodePoolIsolation
open SoraSwap CodePoolIsolation
open CodeQuoteIR (Cells State)
open CodePoolFeeFrame (replay Same)
open CodePoolMachine (resume)

def spills : Cells := [(base+64,.literal 9),(base+152,.literal 4),
  (base+152,.literal 99),(base+192,.literal 20)]
theorem scratch : Allowed spills := by
  simp [Allowed,spills,decoded]
example (regs : Cells) (s : State) (sp : s.reg 31 = .frame base) :
    resume (after s spills regs) = resume s := masked sp scratch regs

-- A spill into the direction argument is outside the decoded store set.
example : ¬ Allowed [(base+40,.literal 99)] := by simp [Allowed,decoded]
example : ¬ Allowed [(base+24,.literal 99)] := by simp [Allowed,decoded]
example : ∃ final, replay ⟨false,true,.zero,false⟩ FillCredit.program FillCredit.initial 256 =
    some (.zeroDivisor [.read .shares],final) ∧ Same FillCredit.initial final :=
  CodePoolFeeFrame.recorded _
example : ∃ final, replay ⟨false,false,.positive,true⟩ FillCredit.program FillCredit.initial 256 =
    some (.returned [.read .shares,.read .quote,.store .quote (some .quote) (some .quote)],final)
      ∧ Same FillCredit.initial final :=
  CodePoolFeeFrame.recorded _
""", ROOT / "formal")

    def test_coverage(self):
        check_bundle(MODEL + """
example : check (grant []) [] [] "head" "tail" = true := by decide +kernel
example : check ⟨none,none,[]⟩ [] [] "head" "tail" = false := by decide +kernel
example : check (grant []) [] ["unlisted"] "head" "tail" = false := by decide +kernel
example : check (grant []) [] [] "head" key = false := by decide +kernel
example : check (grant []) [0] [] key "tail" = false := by decide +kernel
""", ROOT / "formal")

    def test_cross_field(self):
        check_bundle(MODEL + """
example : crosses "head-7" = true := by decide +kernel
example : crosses "-7198" = true := by decide +kernel
example : crosses "198141" = true := by decide +kernel
example : crosses "63alice" = true := by decide +kernel
example : crosses "unitvault" = true := by decide +kernel
example : crosses "unit278" = true := by decide +kernel
example : crosses "278tail" = true := by decide +kernel
""", ROOT / "formal")
