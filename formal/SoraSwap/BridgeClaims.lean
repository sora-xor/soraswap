/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeReconciliation

/-! The positive SCCP release fact shared by the native and local proofs.
The face value and charged fee field come from the terminal record. The
gross payout is the actual release quantity, before splitting credits. -/
namespace SoraSwap.BridgeClaims

structure Payout where
  burn : Nat
  network : Nat
  revision : Nat
  face : Nat
  sender : Nat
  recipient : Nat
  fee : Nat
  gross : Nat
  deriving DecidableEq, Repr

def unit : Nat := 10 ^ 19

def units (x : Payout) := x.gross * unit

def net (x : Payout) := (x.gross - min x.fee x.gross) * unit

def feeUnits (x : Payout) := min x.fee x.gross * unit

theorem split (x : Payout) : net x + feeUnits x = units x := by
  unfold net feeUnits units
  rw [← Nat.add_mul,Nat.sub_add_cancel (Nat.min_le_right _ _)]

theorem positive (x : Payout) : 0 < units x ↔ 0 < x.gross := by
  simp [units,unit]

end SoraSwap.BridgeClaims
