# SPDX-License-Identifier: Apache-2.0
"""Scale admission on image-derived escrow transfers, full books and batches."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_escrow_commit import _image
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = "import SoraSwap.CodeEscrowScale\n" + _image() + """
open CodeEscrowScale (strict packet enforce Stored Fits)
open CodeEscrowHistory (Attempt accepted Local)
open LedgerScale (Safe AtScale tick limit)
set_option exponentiation.threshold 512

def scale (a : Nat) := if a = 10 then 27 else 28
def precise := strict (n := 4) scale
def aligned : Call 4 := .openEscrow 2 10 20 15 42
def funded := commit image cfg (precise maker) start 4 aligned
theorem localBook : Local start := by
  simp [Local,start,EscrowExecution.Projection.initial]
theorem safe : Safe scale start.ledger := by
  constructor
  · intro a
    by_cases h : a = 10 <;> by_cases g : a = 11 <;>
      simp [start,EscrowExecution.Projection.initial,till,h,g] <;> decide +kernel
  · intro a
    unfold scale
    split <;> decide +kernel
  · intro a
    by_cases h : a = 10 <;> simp [tick,scale,start,EscrowExecution.Projection.initial,till,h]
  · intro a i
    by_cases h : a = 10 <;> by_cases who : i = 0 <;>
      simp [tick,scale,start,EscrowExecution.Projection.initial,till,h,who]
  · intro a
    by_cases h : a = 10 <;> by_cases g : a = 11 <;>
      simp [limit,tick,scale,start,EscrowExecution.Projection.initial,till,h,g] <;> decide +kernel
"""


class EscrowScaleTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeEscrowScale")

    def test_scale_only_filters_the_actual_transfer(self):
        check_bundle(MODEL + """
#guard tick scale 10 == 10 && tick scale 11 == 1
#guard packet image cfg maker start 4 offer == some ⟨10,.transfer 0 1 13⟩
#guard packet image cfg (precise maker) start 4 offer == some ⟨10,.transfer 0 1 13⟩
#guard (held.book 4).isSome && (execute image cfg (precise maker) start 4 offer).isNone
#guard observe (commit image cfg (precise maker) start 4 offer) == observe start
#guard funded.ledger.balance 10 1 == 20 && funded.ledger.balance 10 0 == 30
#guard (funded.book 4).map (·.terms.amount) == some 20
#guard (execute image cfg (precise (actor 3)) start 5 (.openEscrow 0 11 3 0 33)).isSome
#guard (execute image cfg (precise {maker with auth := fun _ _ => false}) start 4 aligned).isNone
example (out : Result 4) : execute image cfg (precise maker) start 4 offer = some out ↔
    execute image cfg maker start 4 offer = some out ∧
      CodeEscrowScale.Precise scale (packet image cfg maker start 4 offer) ∧
      Safe scale out.state.ledger := CodeEscrowScale.execute_iff safe
example {x} (ok : CodeEscrowImage.Checked x) (out : Result 4) (ctx : Context 4)
    (op : Call 4) (i : Nat) : execute x.file cfg (precise ctx) start i op = some out ↔
    execute x.file cfg ctx start i op = some out ∧
      CodeEscrowScale.Precise scale (packet x.file cfg ctx start i op) :=
  CodeEscrowScale.settle ok localBook safe
""", ROOT / "formal")

    def test_all_exits_check_the_stored_principal(self):
        check_bundle(MODEL + """
-- Keep the aligned ledger while importing a prior offer with an inexact amount.
def imported := {funded with book := held.book}
def exits : List (Context 4 × Call 4 × Fin 4) :=
  [(taker,.accept 42,2),(delivered 4 42,.trigger,2),(maker,.cancel,0),(actor 3 16,.refund,0)]
#guard exits.all fun (ctx,op,dst) =>
  packet image cfg ctx imported 4 op == some ⟨10,.transfer 1 dst 13⟩ &&
    (execute image cfg ctx imported 4 op).isSome &&
    (execute image cfg (precise ctx) imported 4 op).isNone &&
    observe (commit image cfg (precise ctx) imported 4 op) == observe imported &&
    packet image cfg ctx funded 4 op == some ⟨10,.transfer 1 dst 20⟩ &&
    (execute image cfg (precise ctx) funded 4 op).isSome
def zero := Escrow.write start 4 ⟨⟨0,10,0,15,.escrow 2 42⟩,12,none⟩ till
#guard (packet image cfg taker zero 4 (.accept 42)).isNone
#guard (execute image cfg (precise {taker with auth := fun _ _ => false}) zero 4
  (.accept 42)).isSome
""", ROOT / "formal")

    def test_asset_capacity_boundary(self):
        check_bundle(MODEL + """
def atSupply (q : Nat) : Escrow.State 4 :=
  EscrowExecution.Projection.initial ⟨fun _ => .unlimited,fun a => if a = 10 then q else 0,
    fun a i => if i = 0 ∧ a = 10 then q else 0⟩
def cap := limit scale 10
def full := atSupply cap
def below := atSupply (cap - 10)
#guard (execute image cfg (precise maker) below 4 aligned).isSome
#guard (execute image cfg maker full 4 aligned).isSome
#guard (execute image cfg (precise maker) full 4 aligned).isNone
#guard observe (commit image cfg (precise maker) full 4 aligned) == observe full
example : AtScale (scale 10) (cap - 10) ∧ ¬ AtScale (scale 10) cap := by
  rw [LedgerScale.atScale_iff (safe.digits 10),LedgerScale.atScale_iff (safe.digits 10)]
  decide +kernel
""", ROOT / "formal")

    def test_accepted_packets_and_rejected_openings_in_one_batch(self):
        check_bundle(MODEL + """
def attempts : List (Attempt 4) :=
  [⟨maker,4,offer⟩,⟨maker,4,aligned⟩,⟨delivered 4 42,4,.trigger⟩,
   ⟨actor 3,5,.openEscrow 0 11 3 0 41⟩,⟨maker,6,aligned⟩,
   ⟨maker,7,.openEscrow 3 10 9 0 1⟩,⟨maker,7,.cancel⟩]
def ordinary := CodeEscrowBatch.run image cfg start attempts
def batch := CodeEscrowBatch.run image cfg start (attempts.map (enforce scale))
#guard ordinary.2 == [true,false,true,true,true,true,true]
#guard batch.2 == [false,true,true,true,true,false,false]
#guard batch.1.ledger.balance 10 1 == 20 && batch.1.ledger.balance 10 2 == 20 &&
  batch.1.ledger.balance 11 1 == 3 && (batch.1.book 7).isNone
#guard CodeEscrowHistory.packets cfg batch.1 (accepted attempts batch.2) ==
  [⟨10,.transfer 0 1 20⟩,⟨10,.transfer 1 2 20⟩,
   ⟨11,.transfer 3 1 3⟩,⟨10,.transfer 0 1 20⟩]
example {x} (ok : CodeEscrowImage.Checked x) (xs : List (Attempt 4)) :
    let plain := CodeEscrowBatch.run x.file cfg start xs
    CodeEscrowBatch.run x.file cfg start (xs.map (enforce scale)) = plain ↔
      Fits scale (CodeEscrowHistory.packets cfg plain.1 (accepted xs plain.2)) :=
  CodeEscrowScale.unchanged ok localBook safe xs
""", ROOT / "formal")

    def test_all_saved_offers_balances_and_finite_reserves_fit(self):
        check_bundle(MODEL + """
example {x} (ok : CodeEscrowImage.Checked x) (xs : List (Attempt 4)) (coin : Nat)
    (ids : List Nat) (distinct : ids.Nodup) :
    let result := CodeEscrowBatch.run x.file cfg start (xs.map (enforce scale))
    Stored scale result.1 ∧
    Fits scale (CodeEscrowHistory.packets cfg result.1 (accepted xs result.2)) ∧
    (∀ i, AtScale (scale coin) (result.1.ledger.balance coin i)) ∧
    AtScale (scale coin) (EscrowExecution.reserved result.1 coin ids) := by
  intro result
  obtain ⟨last,each⟩ := CodeEscrowScale.batch (c := cfg) ok localBook safe xs
  have prior : Stored scale start := by
    simp [Stored,start,EscrowExecution.Projection.initial]
  have book := CodeEscrowScale.stored (c := cfg) ok localBook safe prior xs
  have covered : EscrowExecution.Covered cfg result.1 := by
    unfold result
    rw [CodeEscrowBatch.history ok localBook]
    exact (EscrowExecution.accounting safe.backed
      (CodeEscrowHistory.history cfg start (xs.map (enforce scale)))).2.2.1
  exact ⟨book,each,(last.stored coin).2,CodeEscrowScale.reserves last book covered coin ids distinct⟩
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
