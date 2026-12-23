/- SPDX-License-Identifier: Apache-2.0 -/
import C10WalletSources
import C10CustodyExamples

/-! Principal sources in the vault fixture and in synthetic operation lists.
The zero-quantity cases exercise extraction alone, without ledger admission. -/
namespace WalletIntervalsExample
open SoraSwap
open CustodyExamples (layout ops)
open VaultBatchExamples (batches)
open VaultPostedExamples (unit)
open WalletSources (sources)
open NativeWallet (paid received volume)
set_option Elab.async false

def charges (key : Iroha.AssetKey) (xs : List (Ledger.Op 3)) :=
  (xs.map layout.event).filter fun e => decide (0 < paid key e)

theorem byBatch :
    batches.map (fun b => sources layout b.ops) =
      [[layout.key 10 0],[layout.key 30 0],[layout.key 10 1]] ∧
    sources layout ops = [layout.key 10 0,layout.key 30 0,layout.key 10 1] := by
  exact ⟨rfl,rfl⟩

def shares := (ops.drop 1).take 2

theorem shareInterval :
    shares = [⟨30,.mint 0 (2 * unit)⟩,⟨30,.burn 0 unit⟩] ∧
    sources layout shares = [layout.key 30 0] ∧
    charges (layout.key 30 0) shares = [.burn (layout.key 30 0) unit] ∧
    charges (layout.key 10 0) shares = [] ∧ charges (layout.key 10 1) shares = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Changing just the balance scope excludes the key from every slice. -/
theorem otherScope (xs : List (Ledger.Op 3)) (d : Iroha.DataSpaceId) :
    charges {layout.key 30 0 with scope := .dataspace d} xs = [] := by
  apply WalletSources.empty_iff.mpr
  apply WalletSources.unmapped
  intro a i equal
  have impossible : Iroha.Scope.global = .dataspace d :=
    congrArg Iroha.AssetKey.scope equal
  contradiction

def returned : List (Ledger.Op 3) := [⟨10,.transfer 0 2 unit⟩,⟨10,.transfer 2 0 unit⟩]

theorem fullRefund :
    sources layout returned = [layout.key 10 0,layout.key 10 2] ∧
    volume (paid (layout.key 10 0)) (returned.map layout.event) = unit ∧
    volume (received (layout.key 10 0)) (returned.map layout.event) = unit := by
  exact ⟨rfl,rfl,rfl⟩

def repeated : List (Ledger.Op 3) :=
  [⟨10,.transfer 1 1 unit⟩,⟨10,.transfer 1 1 0⟩,⟨10,.burn 1 0⟩,⟨10,.transfer 1 1 unit⟩]

theorem selfTransfers :
    sources layout repeated = [layout.key 10 1,layout.key 10 1] ∧
    charges (layout.key 10 1) repeated =
      List.replicate 2 (.move (layout.key 10 1) (layout.key 10 1) unit) := by
  exact ⟨rfl,rfl⟩

open Lean in
run_elab do
  for name in #[`WalletIntervalsExample.byBatch,
      `WalletIntervalsExample.shareInterval,
      `WalletIntervalsExample.otherScope,
      `WalletIntervalsExample.fullRefund,
      `WalletIntervalsExample.selfTransfers] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WalletIntervalsExample
