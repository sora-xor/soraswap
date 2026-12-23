# SPDX-License-Identifier: Apache-2.0
"""Kernel checks for quantity round trips and N3x public amount recovery."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle, theorem_audit


HEADER = r"""
import Lean
import SoraSwap.CodeC10N3xAmountsRead
import SoraSwap.N3xIntentExamples
open SoraSwap SoraSwap.AssetNumber SoraSwap.CodeC10N3xAmountsRead
open N3xExecution.Projection
open N3xIntentExamples (cfg ctx units opening mintedPlan burnedPlan paidPlan
  funded redeemed fees)
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 512
"""


class AssetMagnitude(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeC10N3xAmountsRead", "SoraSwap.N3xIntentExamples")

    def test_decimal_limits(self):
        source = HEADER + r"""
theorem digitsAndZeros :
    magnitude 0 = "0" ∧ magnitude 1 = "0.0000000000000000000000000001" ∧
    magnitude (10^28 + 1200 * 10^20) = "1.000012" ∧
    magnitude (1000 * 10^28) = "1000" ∧
    parts (magnitude (10^28 + 1200 * 10^20)) = some (1000012,6) := by
  decide +kernel

theorem boundaries :
    quantity (magnitude (2^511 - 1)) = some (2^511 - 1) ∧
    quantity (magnitude (2^511)) = none ∧
    quantity (magnitude ((2^511-1) * 10^18)) = some ((2^511-1) * 10^18) ∧
    quantity (magnitude (units (2^511-1))) = some (units (2^511-1)) ∧
    quantity (magnitude (units (2^511))) = none := by
  exact ⟨AssetMagnitude.roundtrip (by decide),by decide +kernel,
    AssetMagnitude.atScale (d := 10) ⟨by decide,2^511-1,by decide,by decide +kernel⟩,
    AssetMagnitude.atScale (d := 0) ⟨by decide,2^511-1,by decide,rfl⟩,by decide +kernel⟩

theorem noOtherDecode {q r : Nat} (parsed : quantity (magnitude q) = some r) :
    q = r ∧ ∃ d, LedgerScale.AtScale d q := AssetMagnitude.parsed.mp parsed
"""
        check_bundle(source + theorem_audit(("digitsAndZeros", "boundaries", "noOtherDecode")),
                     ROOT / "formal")

    def test_hub_plan(self):
        source = HEADER + r"""
def whole : Nat → Option Nat := fun _ => some 0
theorem precision : CodeQuoteEval.Scales cfg whole := ⟨rfl,rfl,rfl,rfl⟩

theorem initialCapacity : Capacity cfg opening := by
  constructor
  · intro coin
    change opening.balance coin 0 + (opening.balance coin 1 + (opening.balance coin 2 + 0)) =
      opening.supply coin
    simp [opening]
  · intro coin tick mem _
    simp only [collateral,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> decide +kernel

theorem allAmounts (op : Ledger.Op 3)
    (member : op ∈ mintedPlan.ops ++ burnedPlan.ops ++ paidPlan.ops) :
    let q := LedgerScale.amount op.action
    quantity (magnitude q) = some q := by
  have init : N3xExecution.Invariant cfg emptyBook opening 0 :=
    N3xExecution.start rfl (fun _ => rfl)
  have deposited := funded.settled.advances 0 init
  have burned := redeemed.settled.advances _ deposited
  have room := (initialCapacity.preserves funded.settled.executed).preserves redeemed.settled.executed
  apply AssetMagnitude.atScale (d := digits whole op.asset)
  rcases List.mem_append.mp member with prior | claim
  · rcases List.mem_append.mp prior with deposit | burn
    · exact prepared precision init (by intros; contradiction) funded.quote.prepared deposit
    · exact prepared precision deposited (by intros; contradiction) redeemed.quote.prepared burn
  · exact prepared precision burned (fun _ _ => room) fees.quote.prepared claim

-- Log equality compares the strings without requiring the quantity
-- decoder to accept them. The reader resolves only the displayed names.
def names : CodePublicFrame.Names 3 := ⟨fun _ => "Q",fun _ => "A"⟩
def reader : CodePublicFrame.Reader 3 := ⟨fun _ => some 10,fun _ => some 0⟩
def mint (q : Nat) : Ledger.Op 3 := ⟨10,.mint 0 q⟩

theorem unbounded (q r : Nat) :
    [CodeC10N3xDisclosure.packet names "" (mint q)] =
      [CodeC10N3xDisclosure.packet names "" (mint r)] ↔ q = r := by
  have labels (a : Nat) : ∀ op ∈ [mint a], NamesMatch reader names op := by
    intro op mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨rfl,rfl⟩
  have h := CodeC10N3xAmountsRead.exact (labels q) (labels r) ""
  simpa [mint] using h
"""
        names = ("precision", "initialCapacity", "allAmounts", "unbounded")
        check_bundle(source + theorem_audit(names), ROOT / "formal")

    def test_reserve_capacity_is_needed(self):
        source = HEADER + r"""
-- The abstract N3x invariant allows a net basket of zero and an
-- arbitrarily large fee reserve. Construct a backed mathematical
-- ledger with a reserve one whole token beyond the codec limit.
def large := units (2^511)
def book : Book :=
  ⟨⟨⟨0,large,large⟩,⟨0,0,0⟩,⟨0,0,0⟩,0⟩,large,0,0⟩
def vault : Ledger.State 3 :=
  ⟨fun _ => .closed,fun a => if a = 10 then large else 0,
    fun a i => if a = 10 ∧ i = 1 then large else 0⟩

theorem unconstrained : N3xExecution.Invariant cfg book vault 0 ∧
    Ledger.Backed vault ∧ ¬ Capacity cfg vault := by
  refine ⟨⟨⟨?_,rfl,?_⟩,by decide,rfl⟩,?_,?_⟩
  · constructor
    · exact ⟨rfl,Nat.dvd_zero _,Nat.dvd_mul_left _ _⟩
    · exact ⟨rfl,Nat.dvd_zero _,Nat.dvd_zero _⟩
    · exact ⟨rfl,Nat.dvd_zero _,Nat.dvd_zero _⟩
    · exact Nat.le_refl _
    · exact Nat.zero_le _
    · exact Nat.dvd_zero _
  · intro coin
    by_cases h : coin = 10
    · subst coin; rfl
    · by_cases a : 11 = coin <;> by_cases b : 12 = coin <;>
        simp [cfg,book,vault,N3xLedger.totalAt,h,Ne.symm h,a,b]
  · intro coin
    by_cases h : coin = 10
    · subst coin; rfl
    · simp [vault,h]; rfl
  · intro cap
    have impossible : large < large := cap.supply 10 (units 1) (by decide) (by decide)
    exact (Nat.lt_irrefl _ impossible)

theorem unprintable :
    (execute cfg ctx book vault (.claimFees 2)).isSome = true ∧
    (claimPlan cfg.hub book 2).ops = [⟨10,.transfer 1 2 large⟩] ∧
    quantity (magnitude large) = none := by
  decide +kernel
"""
        check_bundle(source + theorem_audit(("unconstrained", "unprintable")), ROOT / "formal")
