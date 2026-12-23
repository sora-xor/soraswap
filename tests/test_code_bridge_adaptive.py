# SPDX-License-Identifier: Apache-2.0
"""Scope, adaptive disclosure and credential coverage across receipt boundaries."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_bridge_commit import _image
from test_code_bridge_release import COMMON
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
IMPORTS = """
import SoraSwap.CodeBridgeAdaptive
import SoraSwap.PermitFunding
"""
SESSION = """
open CodeBridgeSession (Scope Same within)
open CodeBridgeAdaptive (Plan Response collect)
def bounds : Scope :=
  ⟨fun k => k = 8,fun k => k = 7,fun r => r = 4,fun i => i = 5,fun i => i = 1⟩
def init : BridgePosted.State 4 := ⟨start,fun _ => none⟩
def sequence : Plan 4 bounds :=
  .ask compact cfg 0 (.relay (send 4 5 11)) ⟨rfl,rfl,rfl⟩ fun first =>
    if first.2 then
      .ask explicit cfg 3 action ⟨rfl,rfl⟩ fun second =>
        if second.2 then .ask compact cfg 3 action ⟨rfl,rfl⟩ fun _ => .done else .done
    else .ask compact cfg 0 (.register 8 20 81 28) rfl fun _ => .done
def occupied : BridgePosted.State 4 :=
  ⟨{start with
      outbound := fun i => if i = 5 then none else some ⟨9,1,43,7,3⟩
      locked := fun k => if k = 7 then 0 else 81
      consumed := fun i => i != 1},
    fun k => if k = 8 then none else some ⟨9,1,21,7,3⟩⟩
"""


class BridgeAdaptiveTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeBridgeAdaptive", "SoraSwap.PermitFunding")
        cls.subject = IMPORTS + _image() + COMMON + SESSION

    def test_observation_depends_on_admissions(self):
        check_bundle(self.subject + """
example : Same bounds init occupied := by
  constructor <;> intro i visible <;> simp [bounds] at visible <;> subst i <;> rfl
example : ¬ within bounds cfg (.relay (send 4 6 11)) := fun h => by
  have no : (6 : Nat) = 5 := h.2.2
  contradiction
def inspect (auth : Ledger.Admit 4) (s : BridgePosted.State 4) :=
  (collect image auth s sequence).map (fun r => (r.1.map (·.publications),r.2))
#guard (inspect grant init).map Prod.snd == [true,true,false]
#guard (inspect deny init).map Prod.snd == [false,false]
#guard inspect grant init == inspect grant occupied
#guard inspect deny init == inspect deny occupied
#guard ((collect image grant init sequence).getLast?.bind (·.1)).map (·.trace.final) ==
  some (.aborted 5 27)
""", ROOT / "formal")

    def test_whole_transcript_coverage(self):
        check_bundle(self.subject + """
def renderSession (rows : List (Response 4)) :=
  frame (rows.map fun row => if row.2 then "ok" else "denied")
def output (c : Credentials) (ts : List String) :=
  CodeBridgeAdaptive.release image grant init sequence renderSession (frame ["before"])
    (frame ["after"]) codecs c sentEvents [] ts
#guard output (creds []) [] == some (frame ["before","ok","ok","denied","after"])
#guard (output ⟨none,none,[]⟩ []).isNone
#guard ["beforeok","okok","okdenied","deniedafter"].all
  (fun t => (output (creds [t]) [t]).isNone)
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
