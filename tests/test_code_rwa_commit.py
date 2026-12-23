# SPDX-License-Identifier: Apache-2.0
"""RWA issuance and redemption through compiled calls, rollback and terminal history."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_rwa_image import _rwa, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeRwaScale
open SoraSwap
open CodeRwaDirectory (Directory Market empty config view reserved Valid)
open CodeRwaShared (issue execute commit layout)
open CodeRwaSelect (Encoding)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

abbrev D := Directory 4 5 3
def scale := 10 ^ 28
def price := 3 * scale / 2
def z : Encoding := ⟨none,none⟩
def explicit : Encoding := ⟨some 28,some 7200⟩
def grant : Ledger.Admit 4 := fun _ _ => true
def navOnly : Ledger.Admit 4 := fun _ op => op.asset == 20
def till : Ledger.State 4 :=
  ⟨fun _ => .closed, fun a => if a = 10 then 20 else if a = 20 then 40 else 0,
   fun a i => if a = 10 ∧ i = 0 then 20 else if a = 20 ∧ i = 2 then 40 else 0⟩
def start : D := empty till 1
def initialM : Market 4 := ⟨2,10,20,1,price,20,0,1,7200⟩
def before : Market 4 := {initialM with reserved := 5}
def market := (CodeRwaDirectory.issue start 0 2 10 20 1 price 20).getD start
def pending := CodeRwaDirectory.commit grant market 0 0 7 (.request 2 5 0)
def quoted := CodeRwaDirectory.commit grant pending 0 2 8 (.report (9*scale) 8 3)
def paid := CodeRwaDirectory.commit grant quoted 1 2 7207 (.settle 2)
def cfg := config pending before
def book := view pending before
"""


def _image():
    return MODEL + f"def image : CodeImage.File := {_rwa(_table(), _words())}\n"


class RwaCommitTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeRwaScale")

    def test_scale_checked_ledger_and_misaligned_request(self):
        check_bundle(_image() + """
def scaleOf (asset : Ledger.Asset) := if asset = 10 then 27 else 28
def startBook := view market initialM
def checked := LedgerScale.checked scaleOf grant
def ask (admitOp : Ledger.Admit 4) (q : Nat) :=
  CodeRwaCommit.execute image z cfg admitOp startBook 0 7 (.request 2 q 0)
#guard (ask grant 5).isSome && (ask checked 5).isNone
#guard (ask checked 10).isSome
#guard (CodeRwaCommit.run image z cfg checked book 2 8 (.settle 2)).isNone
#guard (CodeRwaCommit.commit image z cfg checked book 2 8 (.settle 2)).ledger.balance 20 0 == 0
example {x} (ok : CodeRwaImage.Checked x) (safe : LedgerScale.Safe scaleOf till) :
    CodeRwaCommit.run x.file z cfg checked startBook 0 7 (.request 2 10 0) =
    CodeRwaCommit.run x.file z cfg grant startBook 0 7 (.request 2 10 0) := by
  have layout : CodeRwaSelect.Accurate z cfg startBook := ⟨rfl,rfl⟩
  apply CodeRwaScale.same ok layout safe
  simp [CodeRwaScale.Precise,RedemptionPosted.payments,LedgerScale.Aligned,
    LedgerScale.tick,LedgerScale.amount,scaleOf,cfg,config,before,initialM]
""", ROOT / "formal")

    def test_issue_shared_custody_recorded_market_and_payout(self):
        check_bundle(_image() + """
def first := (issue image start 0 2 10 20 1 price 20).getD start
def both := (issue image first 1 3 10 20 1 price 12).getD first
def left := commit image z grant both 0 0 7 (.request 2 5 0)
def right := commit image explicit grant left 1 0 9 (.request 3 3 0)
def changed := commit image z grant right 0 2 10 (.report (9*scale) 8 3)
def short := commit image z grant changed 0 2 11 (.window 1)
def recent : Encoding := ⟨none,some 1⟩
def posted := commit image recent grant short 1 2 7207 (.settle 2)
def closed := commit image explicit grant posted 0 0 9000 (.cancel 3)
#guard (issue image start 0 2 10 20 1 0 20).isNone
#guard (issue image first 0 3 11 21 1 price 100).isNone
#guard (both.markets 0).map (·.controller) == some 2 && (both.markets 1).map (·.controller) == some 3
#guard both.ledger.balance 10 0 == 20 && both.ledger.balance 10 1 == 0
#guard (execute image z grant left 1 0 8 (.request 2 3 0)).isNone
#guard (execute image z grant left 2 0 8 (.request 0 3 0)).isNone
#guard reserved right 10 == 8 && right.ledger.balance 10 1 == 8
#guard (short.rows 2).map (fun r => (r.1,r.2.price,r.2.payout,r.2.deadline)) == some (0,price,7,7207)
#guard (execute image recent grant short 1 3 7207 (.settle 2)).isNone
#guard (execute image recent grant short 1 2 7208 (.settle 2)).isNone
#guard (execute image recent grant short 1 3 7207 (.cancel 2)).isNone
#guard (posted.rows 2).map (·.2.status) == some 2 && reserved posted 10 == 3
#guard posted.ledger.balance 20 0 == 7 && posted.ledger.balance 20 2 == 33
#guard posted.ledger.balance 10 2 == 5 && posted.ledger.balance 10 1 == 3
#guard (posted.markets 0).map (·.total) == some 3 && (posted.markets 1).map (·.reserved) == some 3
#guard (closed.rows 3).map (·.2.status) == some 3 && closed.ledger.balance 10 0 == 15
#guard reserved closed 10 == 0 && closed.ledger.balance 10 1 == 0
#guard (execute image recent grant closed 2 0 9001 (.cancel 2)).isNone
#guard (execute image explicit grant closed 1 3 9001 (.settle 3)).isNone
#guard (CodeRwaCommit.run image z cfg grant book 2 7207 (.settle 2)).map Prod.snd == some (some 7)
""", ROOT / "formal")

    def test_posting_requires_typed_storage_and_payment_packets(self):
        check_bundle(_image() + """
open CodeRwaMachine (Result Event)
open CodeRwaSpec (spec)
def malformed (e : Event) : Result :=
  {spec (.settle .ok) with log := (spec (.settle .ok)).log.set 32 e}
def stage := CodeRwaDecode.stage z cfg book 2 7207 (.settle 2)
example : stage (spec (.settle .ok)) = CodeRwaBatch.expected cfg book 2 7207 (.settle 2) := rfl
example : stage (malformed (.payment 2661 44 [.subject,.authority,.field 14,.field 16,.raw 1])) =
    none := rfl
example : stage (malformed (.payment 2661 44 [.subject,.authority,.field 16,.field 14,.raw 0])) =
    none := rfl
example : stage (malformed (.payment 2661 34 [.subject,.authority,.field 14,.field 16,.raw 0])) =
    none := rfl
example : stage {spec (.settle .ok) with final := .returned .authority} = none := rfl
example : stage {spec (.settle .ok) with log := (spec (.settle .ok)).log.dropLast} = none := rfl
def init := CodeRwaShared.initRow start 0 2 10 20 1 price 20
example : init (spec (.issue .ok)) = some market := rfl
example : init {spec (.issue .ok) with log := (spec (.issue .ok)).log.dropLast} = none := rfl
example : init {spec (.issue .ok) with
    log := (spec (.issue .ok)).log ++ [.payment 0 44 [.authority,.subject,.share,.qty,.raw 0]]} =
    none := rfl
-- Alter the mode of the first packet and the opcode of the second independently.
def mutateWord (pc delta : Nat) :=
  {image with raw := image.raw ^^^ (delta <<< (8*image.offset + 32*pc))}
#guard (execute (mutateWord 2610 1) z grant pending 0 2 7207 (.settle 2)).isNone
#guard (execute (mutateWord 2661 14) z grant pending 0 2 7207 (.settle 2)).isNone
""", ROOT / "formal")

    def test_failed_second_leg_has_no_return_or_partial_payment(self):
        check_bundle(_image() + """
def mid := Ledger.commit navOnly pending.ledger [⟨20,.transfer 2 0 7⟩]
example : mid.balance 20 0 = 7 ∧ mid.balance 20 2 = 33 := by decide +kernel
example : Ledger.step navOnly mid ⟨10,.transfer 1 2 5⟩ = none := rfl
#guard (CodeRwaBatch.preview image z cfg book 2 7207 (.settle 2)).map (·.result) == some (some 7)
#guard (CodeRwaCommit.run image z cfg navOnly book 2 7207 (.settle 2)).isNone
def denied := commit image z navOnly pending 0 2 7207 (.settle 2)
#guard denied.ledger.balance 20 0 == 0 && denied.ledger.balance 20 2 == 40
#guard denied.ledger.balance 10 1 == 5 && reserved denied 10 == 5
#guard (denied.rows 2).map (·.2.status) == some 1
example {x} (ok : CodeRwaImage.Checked x) :
    CodeRwaCommit.run x.file z cfg navOnly book 2 7207 (.settle 2) = none ∧
    CodeRwaCommit.commit x.file z cfg navOnly book 2 7207 (.settle 2) = book ∧
    Ledger.commit navOnly book.ledger (RedemptionPosted.payments cfg book 2 (.settle 2)) =
      book.ledger :=
  CodeRwaCommit.rollback (r := ⟨0,5,price,7,7207,1⟩) (mid := mid) ok ⟨rfl,rfl⟩ rfl rfl rfl 7207
""", ROOT / "formal")

    def test_checked_history_freezes_and_closes_ticket(self):
        check_bundle(MODEL + """
open CodeRwaFinality (Run)
theorem ask : layout z market 0 (.request 2 5 0) := by
  refine ⟨by simp [CodeRwaSelect.Plain],fun w h => ?_⟩
  have hit : market.markets 0 = some initialM := rfl
  cases hit.symm.trans h
  exact ⟨rfl,rfl⟩
theorem mark : layout z pending 0 (.report (9*scale) 8 3) := by
  refine ⟨by simp [CodeRwaSelect.Plain],fun w h => ?_⟩
  have hit : pending.markets 0 = some before := rfl
  cases hit.symm.trans h
  exact ⟨rfl,rfl⟩
theorem redeem : layout z quoted 1 (.settle 2) := by
  refine ⟨by simp [CodeRwaSelect.Plain],fun w h => ?_⟩
  have hit : quoted.markets 0 = some {before with price := 9*scale,total := 8,status := 3} := rfl
  cases hit.symm.trans h
  exact ⟨rfl,rfl⟩
theorem initial : Valid start := by
  apply CodeRwaDirectory.initial
  intro coin
  by_cases share : coin = 10
  · simp [till,share]; decide +kernel
  · by_cases nav : coin = 20 <;> simp [till,share,nav] <;> decide +kernel
theorem safe (d : D) (k : Fin 3) (a : Fin 4) (op : Redemption.Action 5) (away : a ≠ d.custody) :
    true = true → CodeRwaDirectory.Protected d k a op := by
  intro _ w _
  constructor
  · cases op <;> simp [Redemption.Separate,config,away]
  · exact fun _ _ _ => away
example {x} (ok : CodeRwaImage.Checked x) : Valid pending := by
  have issued : (issue x.file start 0 2 10 20 1 price 20).getD start = market := by
    rw [CodeRwaShared.issued ok]
    rfl
  have setup : Run x true start market := (Run.start start).add issued
  have asked := setup.attempt grant 0 0 7 (.request 2 5 0) ask (safe _ _ _ _ (by decide +kernel))
  rw [CodeRwaShared.committed ok ask] at asked
  exact (CodeRwaFinality.backing ok asked initial).1
example {x} (ok : CodeRwaImage.Checked x) (auth : Ledger.Admit 4) (who : Fin 4) :
    paid.rows 2 = some (0,⟨0,5,price,7,7207,2⟩) ∧
    execute x.file z auth paid 0 who 7208 (.request 2 1 0) = none ∧
    execute x.file z auth paid 0 who 7208 (.settle 2) = none ∧
    execute x.file z auth paid 0 who 7208 (.cancel 2) = none := by
  have opened : execute x.file z grant market 0 0 7 (.request 2 5 0) = some pending := by
    rw [CodeRwaShared.posted ok ask]; rfl
  have closed : execute x.file z grant quoted 1 2 7207 (.settle 2) = some paid := by
    rw [CodeRwaShared.posted ok redeem]; rfl
  have hist : Run x true pending quoted := by
    have h := (Run.start (x := x) pending).attempt grant 0 2 8 (.report (9*scale) 8 3)
      mark (safe _ _ _ _ (by decide +kernel))
    rw [CodeRwaShared.committed ok mark] at h
    exact h
  obtain ⟨w,hit,_,_,_,_,_,_,row,_⟩ := CodeRwaFinality.original ok ask opened hist redeem closed
  have market0 : market.markets 0 = some initialM := rfl
  cases market0.symm.trans hit
  have final (op : Redemption.Action 5) (plain : CodeRwaSelect.Plain op) : layout z paid 0 op := by
    refine ⟨plain,fun t h => ?_⟩
    have atMarket : paid.markets 0 = some {initialM with price := 9*scale,total := 3,status := 3} := rfl
    have selected : CodeRwaDirectory.target paid 0 op = 0 := by
      clear h plain
      cases op <;> try rfl
      all_goals rename_i i; revert i; decide +kernel
    rw [selected] at h
    cases atMarket.symm.trans h
    exact ⟨rfl,rfl⟩
  exact ⟨row,CodeRwaFinality.finality (auth := grant) (k := 1) (a := 2) (slot := 7207)
    ok (.inl ⟨redeem,closed⟩) (.start (protect := false) paid)
    auth 0 who 7208 1 (final _ (by trivial)) (final _ (by trivial)) (final _ (by trivial))⟩
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
