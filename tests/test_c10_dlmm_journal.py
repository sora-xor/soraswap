# SPDX-License-Identifier: Apache-2.0
"""Locate a selected DLMM payment within an interleaved invocation history."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle


class DlmmJournal(unittest.TestCase):
    def test_repeated_payment(self):
        build_lean_modules("SoraSwap.CodeC10DlmmJournal", "SoraSwap.LiquidityPostedExamples",
                           "SoraSwap.CredentialExamples")
        check_bundle("""
import SoraSwap.CredentialExamples
import SoraSwap.CodeC10DlmmJournal
import SoraSwap.LiquidityPostedExamples
open SoraSwap
open MultiSigner (Step ledger)
open PostedHistory (Batch batch posted)
open LiquidityPostedExamples (opening history fund swap pay denied unit)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

-- A replay with other intervening payments matches changes without
-- requiring the same ledger or the same admission function.
example {n : Nat} {a b s t : Ledger.State n} {f g : Ledger.Admit n}
    {ops : List (Ledger.Op n)} {asset : Ledger.Asset} {actor : Fin n} {paid : Nat}
    (localRun : Ledger.run f a ops = some b) (globalRun : Ledger.run g s ops = some t)
    (credit : b.balance asset actor = a.balance asset actor + paid) :
    t.balance asset actor = s.balance asset actor + paid := by
  have change := (CodeC10DlmmJournal.delta localRun globalRun).accounts asset actor
  omega

-- Exercise the ledger projection alone. Repeated tags would fail the
-- separate signer replay check. All three successful removals have the
-- same batch payload as the two refusals.
def journal : List (Step CredentialExamples.users 3) :=
  history CredentialExamples.users ++
    [.invoke fund,.invoke denied,.invoke pay,.invoke swap,.invoke fund,.invoke pay]

def chosen : List (Batch 3) := [batch fund,batch swap,batch pay,batch pay,batch swap]

theorem committed : posted opening journal =
    [batch fund,batch swap,batch pay,batch fund,batch pay,batch swap,batch fund,batch pay] := rfl

theorem ordered : chosen.Sublist (posted opening journal) := by
  rw [committed]
  exact .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ (.cons_cons _ (.cons_cons _
    (.cons _ (.cons _ .slnil)))))))

-- Membership alone admits the first and last successful occurrences.
-- The earlier one lacks the required prefix, the later one the suffix.
example : batch denied = batch pay ∧
    (posted opening journal)[2]? = some (batch pay) ∧
    (posted opening journal)[7]? = some (batch pay) ∧
    (Ledger.run denied.inv.auth (ledger opening (journal.take 5)) denied.inv.ops).isNone ∧
    (ledger opening (journal.take 3)).balance 11 0 = 2 * unit ∧
    (ledger opening (journal.take 6)).balance 11 0 = 0 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- To distinguish all the candidates it suffices to check the entry name,
-- successful commitment and the lengths on both sides of the witness.
def possible (i : Nat) :=
  let l := journal.take i
  match journal.drop i with
  | .invoke x :: r =>
    let u := ledger opening l
    let t := ledger opening (l ++ [Step.invoke x])
    decide ((batch pay).name = (batch x).name) &&
      (Ledger.run x.inv.auth u x.inv.ops).isSome &&
      decide ((chosen.take 3).length ≤ (posted opening l).length) &&
      decide ((chosen.drop 4).length ≤ (posted t r).length)
  | _ => false

theorem onlySix : (List.range journal.length).filter possible = [6] := by
  decide +kernel

example : ∃ l x r t, PostedCut.At opening journal chosen 3 (batch pay) l x r t ∧
    l.length = 6 ∧ x = pay ∧ r = [.invoke swap,.invoke fund,.invoke pay] ∧
    (ledger opening l).balance 11 0 = 0 ∧ t.balance 11 0 = 4 * unit := by
  obtain ⟨l,x,r,t,atCut⟩ := PostedCut.selected (i := 3) (b := batch pay) ordered rfl
  have before := atCut.before.length_le
  have after := atCut.after.length_le
  have name := congrArg Batch.name atCut.entry
  have live : possible l.length = true := by
    unfold possible
    rw [atCut.split,List.take_left,List.drop_left]
    simp only [atCut.closing,Bool.and_eq_true,decide_eq_true_eq,atCut.commit,Option.isSome_some]
    exact ⟨⟨⟨name,trivial⟩,before⟩,after⟩
  have inside : l.length < journal.length := by
    rw [atCut.split,List.length_append,List.length_cons]
    omega
  have index := List.mem_filter.mpr ⟨List.mem_range.mpr inside,live⟩
  rw [onlySix,List.mem_singleton] at index
  have left : journal.take 6 = l := by rw [← index,atCut.split,List.take_left]
  have right : journal.drop 6 = .invoke x :: r := by rw [← index,atCut.split,List.drop_left]
  change [Step.invoke pay,.invoke swap,.invoke fund,.invoke pay] = .invoke x :: r at right
  obtain ⟨first,rest⟩ := List.cons.inj right
  cases first
  exact ⟨l,pay,r,t,atCut,index,rfl,rest.symm,by rw [← left]; rfl,
    by rw [← atCut.closing,← left]; rfl⟩
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
