# SPDX-License-Identifier: Apache-2.0
"""Check the C10 N3x site sequence, quote tables and ledger outcomes."""
import os
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import c10_header
from check_asset_access import check_bundle, theorem_audit


HEADER = """
import Lean
import SoraSwap.CodeC10N3xBatch
import SoraSwap.N3xIntentExamples
open SoraSwap SoraSwap.CodeC10N3xBatch SoraSwap.N3xExecution.Projection
open N3xIntentExamples (cfg ctx opening units mintedPlan mintedLedger burnedPlan burnedLedger
  paidPlan paidLedger denyMint)
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
set_option Elab.async false

def funding : Input 3 := .deposit (units 10) (units 10) (units 20)
def redeem : Input 3 := .burn (units 36)
def path (b : Book) (request : Input 3) :=
  (batch cfg ctx b request).map fun item => (card item.1).pc
"""


class N3xBatch(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeC10N3xBatch", "SoraSwap.N3xIntentExamples")

    def test_order(self):
        source = HEADER + """
theorem order :
    path emptyBook funding = [967,1005,1043,1063] ∧
    path mintedPlan.book redeem = [310,348,386,424] ∧
    path burnedPlan.book (.claimFees 2) = [746,784,822] ∧
    path paidPlan.book (.claimFees 2) = [] ∧
    path emptyBook (.tolerance 12) = [] := by decide +kernel

-- The site projection skips zero transfers even for an unapproved request.
theorem skip :
    path emptyBook (.deposit (units 10) 0 (units 20)) = [967,1043,1063] ∧
    (prepare cfg ctx emptyBook (.deposit (units 10) 0 (units 20))).isNone = true ∧
    (prepare cfg ctx paidPlan.book (.claimFees 2)).isNone = true ∧
    (prepare cfg ctx burnedPlan.book (.claimFees cfg.hub.vault)).isNone = true := by decide +kernel

theorem exactFees : (batch cfg ctx burnedPlan.book (.claimFees 2)).map Prod.snd =
    [⟨10,.transfer 1 2 (units 1)⟩,⟨11,.transfer 1 2 (units 1)⟩,⟨12,.transfer 1 2 (units 3)⟩] := by rfl
"""
        check_bundle(source + theorem_audit(("order", "skip", "exactFees")), ROOT / "formal")

    @unittest.skipUnless(os.environ.get("SORASWAP_C10_ARTIFACTS"), "requires current C10 artifacts")
    def test_ledger(self):
        raw = (Path(os.environ["SORASWAP_C10_ARTIFACTS"]) / "n3x/n3x_hub.to").read_bytes()
        _, offset, _ = c10_header.parse(raw)
        source = HEADER + f"""
def file : CodeC10Image.File := ⟨"n3x.n3x_hub",{len(raw)},0x{raw[::-1].hex()},{offset}⟩
""" + """
def whole : Nat → Option Nat := fun _ => some 0
def scratch : CodeQuoteEval.Table := fun i j => i + j + 37

theorem body : CodeC10N3xCompute.Verified file := by
  have h : CodeC10N3xCompute.check file = true := by decide +kernel
  simp only [CodeC10N3xCompute.check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem precision : CodeQuoteEval.Scales cfg whole := ⟨rfl,rfl,rfl,rfl⟩

theorem amounts :
    CodeC10N3xCompute.calculate file cfg ctx emptyBook whole scratch 0
      (.deposit (units 10) (units 10) (units 20)) = some [units 36,units 1,units 1,units 2] ∧
    CodeC10N3xCompute.calculate file cfg ctx mintedPlan.book whole scratch 0 (.burn (units 36)) =
      some [units 9,units 9,units 17,0,0,units 1] ∧
    CodeC10N3xCompute.calculate file cfg ctx mintedPlan.book whole scratch 0 (.burn (units 37)) =
      none := by
  simp only [CodeC10N3xCompute.agreement body precision]
  decide +kernel

theorem balances :
    settle file cfg ctx emptyBook opening whole scratch 0 funding = some (mintedPlan,mintedLedger) ∧
    settle file cfg ctx mintedPlan.book mintedLedger whole scratch 0 redeem = some (burnedPlan,burnedLedger) ∧
    settle file cfg ctx burnedPlan.book burnedLedger whole scratch 0 (.claimFees 2) = some (paidPlan,paidLedger) ∧
    settle file cfg ctx paidPlan.book paidLedger whole scratch 0 (.claimFees 2) = none ∧
    settle file cfg denyMint emptyBook opening whole scratch 0 funding = none := by
  simp only [funding,redeem,settle,CodeC10N3xPlan.execution body precision]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩
"""
        names = ("body", "precision", "amounts", "balances")
        check_bundle(source + theorem_audit(names), ROOT / "formal")

    @unittest.skipUnless(os.environ.get("SORASWAP_C10_ARTIFACTS"), "requires current C10 artifacts")
    def test_journal(self):
        build_lean_modules("SoraSwap.CodeC10N3xJournal")
        raw = (Path(os.environ["SORASWAP_C10_ARTIFACTS"]) / "n3x/n3x_hub.to").read_bytes()
        _, offset, _ = c10_header.parse(raw)
        source = "import SoraSwap.CodeC10N3xJournal\n" + HEADER + f"""
def file : CodeC10Image.File := ⟨"n3x.n3x_hub",{len(raw)},0x{raw[::-1].hex()},{offset}⟩
""" + """
open CodeC10N3xJournal (Attempt Snapshot applyCall update run)
def whole : Nat → Option Nat := fun _ => some 0
def scratch : CodeQuoteEval.Table := fun i j => i + j + 37

theorem imageCall (s : Snapshot 3) (a : Attempt 3) :
    applyCall file cfg whole s a = execute cfg a.ctx s.book s.ledger a.input := by
  have body : CodeC10N3xCompute.Verified file := by
    have h : CodeC10N3xCompute.check file = true := by decide +kernel
    simp only [CodeC10N3xCompute.check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩
  have precision : CodeQuoteEval.Scales cfg whole := ⟨rfl,rfl,rfl,rfl⟩
  unfold applyCall
  cases a.input <;> simp only [settle,CodeC10N3xPlan.execution body precision] <;> rfl

-- Deny the last operation of a four-operation deposit, then retry.
-- Reject an excessive burn, a non-owner claim and a second fee claim.
-- A valid tolerance update commits no asset operations.
def attempts : List (Attempt 3) :=
  [⟨denyMint,funding,scratch,0⟩,⟨ctx,funding,scratch,1⟩,
   ⟨ctx,.burn (units 37),scratch,2⟩,⟨ctx,redeem,scratch,3⟩,
   ⟨{ctx with actor := 2},.claimFees 2,scratch,4⟩,⟨ctx,.claimFees 2,scratch,5⟩,
   ⟨ctx,.claimFees 2,scratch,6⟩,⟨ctx,.tolerance 12,scratch,7⟩]

-- Reduce each call before unfolding the rest of the journal.
theorem skipped {s : Snapshot 3} {a : Attempt 3} {tail : List (Attempt 3)}
    (h : execute cfg a.ctx s.book s.ledger a.input = none) :
    run file cfg whole s (a::tail) =
      let out := run file cfg whole s tail
      {out with accepted := false :: out.accepted} := by
  rw [run,imageCall,h]

theorem posted (p : Plan 3) (m : Ledger.State 3) {s : Snapshot 3} {a : Attempt 3}
    {tail : List (Attempt 3)} (h : execute cfg a.ctx s.book s.ledger a.input = some (p,m)) :
    run file cfg whole s (a::tail) =
      let out := run file cfg whole (update s a p m) tail
      ⟨out.final,p.ops ++ out.ops,true :: out.accepted⟩ := by
  rw [run,imageCall,h]

theorem journal :
    run file cfg whole ⟨emptyBook,opening,0⟩ attempts =
      ⟨⟨{paidPlan.book with tolerance := 12},paidLedger,units 5⟩,
       mintedPlan.ops ++ burnedPlan.ops ++ paidPlan.ops,
       [false,true,false,true,false,true,false,true]⟩ := by
  rw [attempts,skipped,posted mintedPlan mintedLedger,skipped,posted burnedPlan burnedLedger,
    skipped,posted paidPlan paidLedger,skipped,
    posted ⟨{paidPlan.book with tolerance := 12},[],none⟩ paidLedger,run]
  all_goals rfl

theorem treasury :
    let out := (run file cfg whole ⟨emptyBook,opening,0⟩ attempts).final
    out.paid = out.book.mintFees + out.book.redeemFees ∧ reserves out.book = 0 ∧
    out.ledger.balance 10 2 = units 1 ∧ out.ledger.balance 11 2 = units 1 ∧
    out.ledger.balance 12 2 = units 3 ∧ out.ledger.supply 13 = 0 := by
  rw [journal]
  decide +kernel
"""
        names = ("imageCall", "skipped", "posted", "journal", "treasury")
        check_bundle(source + theorem_audit(names), ROOT / "formal")
