# SPDX-License-Identifier: Apache-2.0
"""Mutation controls at the FarmCalls contract, dispatch and payment boundaries."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_farm_ledger as farm


class FarmLedger(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = farm.FARM.read_text()
        cls.ledger = farm.MODEL.read_text()
        cls.calls = farm.CALLS.read_text()
        cls.journal = farm.JOURNAL.read_text()

    def test_reviewed_contract_and_projections(self):
        farm.check(self.source, self.ledger)
        # Ignore commentary and token spacing in the contract.
        farm.check(self.source.replace("return amount;", "return /* top-up */ amount ;"),
                   self.ledger, self.calls.replace("def find", "-- owner lookup\ndef find"), self.journal)

    def test_public_surface_and_owner_persistence(self):
        for old, new in (
            ("state StateMap<Name, AccountId> PositionOwner", "state StateMap<int, AccountId> PositionOwner"),
            ("sync_slot() authorize(Entry)", "sync_slot() authorize(AssetOps)"),
            ("stake(Name position, quantity amount)", "stake(quantity amount, Name position)"),
            ("claim(Name position) authorize(AssetOps)", "claim(Name position) authorize(Entry)"),
            ("fn assert_position_owner(", "kotoage fn assert_position_owner("),
            ("view fn main()", "kotoage fn extra() authorize(Entry) {} view fn main()"),
            ("PositionOwner[position] = staker;", "PositionOwner[position] = context::seiyaku_subject();"),
            ("if PositionOwner.contains(key: position)", "if !PositionOwner.contains(key: position)"),
            ("StakeOf[position] = staked - amount;",
             "StakeOf[position] = staked - amount; PositionOwner.remove(key: position);"),
            ("return 1;", "CurrentSlot = 1; return 1;"),
        ):
            with self.subTest(expression=old):
                self.assertIn(old, self.source)
                with self.assertRaises(ValueError):
                    farm.check(self.source.replace(old, new, 1), self.ledger)

    def test_complete_bodies_order_guards_and_transfers(self):
        # Some changes preserve every previously reviewed statement and symbol count.
        sync = "sync_slot_impl(next_slot: context::block_height());"
        checkpoint = "accrue_position(position: position);"
        owner = "assert_position_owner(position: position, staker: staker);"
        for method, old, new in (
            ("stake", sync, sync + " require(amount < 2, FarmError::InvalidStakeAmount);"),
            ("unstake", owner, owner + " require(false, FarmError::StakerMismatch);"),
            ("fund_rewards", "return amount;", "return 0;"),
            ("fund_rewards", sync, sync + " ledger::asset::transfer();"),
            ("fund_rewards", "source: context::authority()", "source: context::seiyaku_subject()"),
            ("claim", sync + "\n        " + checkpoint, checkpoint + " " + sync),
            ("claim", "definition.numeric_scale.unwrap_or(28)", "definition.numeric_scale.unwrap_or(0)"),
            ("claim", "require(reward > 0", "require(reward >= 0"),
            ("claim", "amount: reward,", "amount: accrued,"),
            ("unstake", "destination: staker,", "destination: context::seiyaku_subject(),"),
            ("move_asset_if_needed", "source != destination", "source == destination"),
            ("sync_slot_impl", "next_slot >= CurrentSlot", "next_slot > CurrentSlot"),
        ):
            with self.subTest(method=method, expression=old):
                before, marker, body = self.source.partition(f"fn {method}(")
                self.assertTrue(marker)
                self.assertIn(old, body)
                with self.assertRaises(ValueError):
                    farm.check(before + marker + body.replace(old, new, 1), self.ledger)

    def test_accrual_formulas(self):
        for old, new in (
            ("return 1_000_000_000;", "return 1_000_000;"),
            ("GlobalRewardIndex - RewardDebt", "GlobalRewardIndex + RewardDebt"),
            ("indexed + share - debt", "indexed + share + debt"),
            ("next_slot - CurrentSlot", "CurrentSlot - next_slot"),
            ("+ carry_share(TotalStaked)", "- carry_share(TotalStaked)"),
            ("- (decimal::from_int(value: index_delta)", "+ (decimal::from_int(value: index_delta)"),
            ("GlobalRewardIndex + index_delta", "GlobalRewardIndex - index_delta"),
            ("mode: Rounding::toward_zero", "mode: Rounding::floor"),
            ("if stake_amount == TotalStaked", "if stake_amount <= TotalStaked"),
        ):
            with self.subTest(source=old):
                self.assertIn(old, self.source)
                with self.assertRaises(ValueError):
                    farm.check(self.source.replace(old, new, 1), self.ledger)
        for old, new in (
            ("rewardScale : Nat := 1000000000", "rewardScale : Nat := 1000"),
            ("index - debt", "index + debt"),
            ("indexed + share - debt", "indexed + share"),
            ("height - slot", "slot - height"),
            ("amount * rewardScale + carry", "amount * rewardScale"),
            ("scaled - (delta * total)", "scaled + delta"),
            ("index + delta", "index - delta"),
        ):
            with self.subTest(lean=old):
                self.assertIn(old, self.ledger)
                with self.assertRaisesRegex(ValueError, "farm updates"):
                    farm.check(self.source, self.ledger.replace(old, new, 1))

    def test_lean_call_and_journal_drift(self):
        for old, new in (
            ("key = k then", "key ≠ k then"),
            ("r.2.right.length", "r.2.left.length"),
            ("0 < y.amount", "0 ≤ y.amount"),
            ("Ledger.step y.auth", "Ledger.step (fun _ _ => true)"),
            ("s.payments ++ [y]", "[y] ++ s.payments"),
            ("let q := reward v owed", "let q := reward v p"),
            ("fresh (advance v s r.height).index", "fresh s.farm.index"),
            ("owner = r.caller then", "owner ≠ r.caller then"),
            ("q ≤ site.position.stake", "q < site.position.stake"),
            ("v.tick ∣ q", "q ∣ v.tick"),
            ("s.farm.slot ≤ r.height", "s.farm.slot < r.height"),
            ("requests.foldl", "requests.reverse.foldl"),
        ):
            with self.subTest(calls=old):
                self.assertIn(old, self.calls)
                with self.assertRaisesRegex(ValueError, "FarmCalls"):
                    farm.check(self.source, self.ledger, self.calls.replace(old, new, 1), self.journal)
        for old, new in (
            ("farms.farm.claim", "farms.farm.unstake"),
            ("v.reward,.transfer y.caller v.treasury", "v.reward,.transfer v.treasury y.caller"),
            ("v.principal,.transfer v.treasury", "v.reward,.transfer v.treasury"),
            ("y.auth,[operation v y]", "y.auth,[]"),
            ("(labels y.method, operation", "(labels .stake, operation"),
        ):
            with self.subTest(journal=old):
                self.assertIn(old, self.journal)
                with self.assertRaisesRegex(ValueError, "FarmJournal"):
                    farm.check(self.source, self.ledger, self.calls, self.journal.replace(old, new, 1))


if __name__ == "__main__":
    unittest.main()
