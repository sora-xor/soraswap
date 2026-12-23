# SPDX-License-Identifier: Apache-2.0
"""Referral initialization, typed atomic stores and immutable configuration."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_referral_image import ARTIFACT, _referral, _table, _words
from check_asset_access import check_bundle
from check_code_flow import image

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeReferralDeployment
open SoraSwap CodeReferralDeployment
open CodeReferralSelect (Frame base)
open CodeReferralBatch (run)
open CodeReferralRead (query)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

def args : Args 4 := ⟨10,1,300,6500,3500⟩
def till : Ledger.State 4 :=
  ⟨fun _ => .closed,fun a => if a = 10 then 600 else 0,
   fun a i => if a ≠ 10 then 0 else if i = 0 then 500 else if i = 1 then 100 else 0⟩
theorem backed : Ledger.Backed till := by
  intro a
  by_cases h : a = 10
  · subst a; decide +kernel
  · simp [till,h]; rfl
def host : Host 4 := ⟨fun slot value => (stores args).contains (slot,value)⟩
def allow : Host 4 := ⟨fun _ _ => true⟩
"""


def _model():
    return MODEL + f"def file : CodeImage.File := {_referral(_table(), _words())}\n"


class ReferralDeploymentTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeReferralDeployment")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained ReferralRegistry image")
    def test_retained_initializer_and_arbitrary_compiled_batches(self):
        proof = image(0, "referral.registry", ARTIFACT.read_bytes())
        check_bundle(MODEL + "\nopen CodeImage\n" + proof.source + """
def loaded : CodePolicy.Loaded := ⟨raw0,roots0,certified0⟩
theorem checked : CodeReferralImage.Checked loaded := by
  refine ⟨rfl,fun m => CodeReferralImage.rooted ?_,?_,?_,?_,?_,?_⟩
  · cases m <;> decide +kernel
  all_goals decide +kernel
example (m : Nat) (digits : Option Nat) :
    ∃ d, deploy loaded.file digits host args till m = some d ∧
      d.config = config args digits ∧ d.state = ReferralExecution.initial till m ∧
      ∀ xs, let y := run loaded.file digits d.config d.state xs
        Maintained loaded.file d.config till xs y.1 y.2.1 y.2.2 := by
  let d : Installed 4 m := ⟨config args digits,ReferralExecution.initial till m⟩
  have ready : deploy loaded.file digits host args till m = some d :=
    (admitted checked).mpr ⟨by decide,rfl,rfl⟩
  exact ⟨d,ready,rfl,rfl,batch checked ready backed⟩
""", ROOT / "formal")

    def test_threshold_and_signed_share_guards_precede_natural_conversion(self):
        check_bundle(_model() + """
def rejection (a : Args 4) (error : Nat) :=
  (CodeReferralDecode.inspect file (constructor a)).any fun r =>
    r.final == .aborted 2 error && (CodeReferralDecode.writes r.log).isEmpty &&
      (CodeReferralDecode.packets r.log).isEmpty && (deploy file none allow a till 2).isNone
#guard rejection {args with threshold := 0,direct := -1} 1
#guard rejection {args with direct := -1,parent := 10000} 2
#guard rejection {args with direct := 10001,parent := -1} 2
#guard rejection {args with direct := 10000,parent := -1} 3
#guard rejection {args with parent := 10001} 3
#guard rejection {args with parent := 3499} 4
#guard rejection {args with parent := 3501} 4
#guard (deploy file none allow {args with direct := 0,parent := 10000} till 0).isSome
#guard (deploy file none allow {args with direct := 10000,parent := 0} till 0).isSome
""", ROOT / "formal")

    def test_five_typed_stores_are_atomic_and_do_not_move_assets(self):
        check_bundle(_model() + """
#guard match deploy file (some 26) host args till 2 with
  | none => false
  | some d => CodeReferralRead.config d.config == [10,1,300,6500,3500] &&
    d.config.tick == 100 && d.state.ledger.balance 10 0 == 500 &&
    d.state.ledger.balance 10 1 == 100 && d.state.book 0 == ReferralExecution.blank &&
    d.state.book 1 == ReferralExecution.blank
#guard [3,6,21,11,27].all fun slot =>
  (deploy file none ⟨fun k _ => k != slot⟩ args till 2).isNone
#guard [{args with asset := 9},{args with treasury := 2},{args with threshold := 301},
        {args with direct := 6000,parent := 4000}].all fun a =>
  (deploy file none host a till 2).isNone && (deploy file none allow a till 2).isSome
""", ROOT / "formal")

    def test_reject_changed_write_order_or_extraneous_operations(self):
        check_bundle(_model() + """
open CodeReferralMachine CodeReferralSpec
def frame := constructor args
#guard (decode frame (success (validate ++ installed))).isSome
#guard [validate,validate ++ installed.reverse,validate ++ installed.dropLast,
    validate ++ installed ++ [.write (.lit 3) (.encoded 4 .asset)],
    validate ++ installed ++ [.payment 1703 44 []]].all fun log =>
  (decode frame (success log)).isNone
#guard (decode frame (abort (validate ++ installed) 4)).isNone
example {x : CodePolicy.Loaded} (ok : CodeReferralImage.Checked x)
    (frames : List (Frame 4 2)) (later : ∀ f ∈ frames, f.method ≠ .init)
    (slot : Nat) (v : Cell) : (.lit slot,v) ∉ observed x.file frames :=
  immutable ok frames later slot v
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
