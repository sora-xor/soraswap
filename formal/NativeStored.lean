/- SPDX-License-Identifier: Apache-2.0 -/
import Lean
import Iroha.Core.Events

/-!
Zero may denote either an absent entry or an explicit stored amount.
For successful replay the last write to each key determines which one.
Positive amounts always occupy an entry. Account presence is independent
of this distinction and follows the account events alone.
-/
namespace SoraSwap.NativeStored

open Iroha (Ledger LedgerEvent AssetKey AccountId)

def cell (amount : Nat) (present : Bool) : Option Nat :=
  if present || decide (amount ≠ 0) then some amount else none

/-- Remember how a zero at this key would be stored. A receipt is
    written last, including in a movement from the key to itself. -/
def flag (k : AssetKey) (previous : Bool) : LedgerEvent → Bool
  | .move src dst _ | .relocate src dst =>
    if k = dst then true else if k = src then false else previous
  | .mint dst _ => if k = dst then true else previous
  | .burn src _ => if k = src then false else previous
  | .retire d => if k.definition = d then false else previous
  | .define .. | .account .. => previous

def existence (a : AccountId) (previous : Bool) : LedgerEvent → Bool
  | .account b present => if a = b then present else previous
  | _ => previous

variable {es : List LedgerEvent} {l v : Ledger} {e : LedgerEvent} {previous : Bool}

theorem next (ok : e.apply l = .ok v) :
    (∀ k previous, (l.amount k = 0 → (l.bal k).isSome = previous) →
      v.amount k = 0 → (v.bal k).isSome = flag k previous e) ∧
    ∀ a, v.account a = existence a (l.account a) e := by
  cases e <;>
    simp only [LedgerEvent.apply,Ledger.move,Ledger.burn,Ledger.mint,Ledger.relocate] at ok
  all_goals repeat' first | split at ok | contradiction
  all_goals
    cases ok
    refine ⟨?_,fun _ => rfl⟩
    intro k previous prior
  all_goals simp only [flag,Ledger.amount,Ledger.setSupply,Ledger.setDebited,Ledger.setBal] at *
  all_goals repeat' split
  all_goals first | exact prior | simp_all

theorem zero (ok : Iroha.replay es l = .ok v) (k : AssetKey)
    (prior : l.amount k = 0 → (l.bal k).isSome = previous) :
    v.amount k = 0 → (v.bal k).isSome = es.foldl (flag k) previous := by
  induction es generalizing l previous with
  | nil => cases ok; exact prior
  | cons e rest ih =>
    obtain ⟨mid,first,tail⟩ := Iroha.replay_cons_ok ok
    exact ih tail ((next first).1 k previous prior)

private theorem raw (row : Option Nat) (present : Bool)
    (h : row.getD 0 = 0 → row.isSome = present) : row = cell (row.getD 0) present := by
  cases row with
  | none => rw [← h rfl]; rfl
  | some n =>
    cases n with
    | zero => rw [← h rfl]; rfl
    | succ => simp [cell]

/-- Reconstruct the exact optional entry without replaying arithmetic
    and without assuming a positive amount on any event. -/
theorem balance (ok : Iroha.replay es l = .ok v) (k : AssetKey) :
    v.bal k = cell (v.amount k) (es.foldl (flag k) (l.bal k).isSome) := by
  exact raw (v.bal k) _ (zero ok k (fun _ => rfl))

theorem account (ok : Iroha.replay es l = .ok v) (a : AccountId) :
    v.account a = es.foldl (existence a) (l.account a) := by
  induction es generalizing l with
  | nil => cases ok; rfl
  | cons e rest ih =>
    obtain ⟨mid,first,tail⟩ := Iroha.replay_cons_ok ok
    rw [ih tail,(next first).2,List.foldl_cons]

namespace Example

def source : AssetKey := ⟨⟨0⟩,⟨5⟩,.global⟩
def destination : AssetKey := ⟨⟨1⟩,⟨5⟩,.global⟩

/-- Both amounts are zero. Only the source has an explicit balance row. -/
def opening : Ledger where
  spec _ := some ⟨some 0⟩
  bal k := if k = source then some 0 else none
  supply _ := 0
  account _ := true

def read (events : List LedgerEvent) :=
  (Iroha.replay events opening).toOption.map fun out =>
    (out.bal source,out.bal destination,out.account source.account)

theorem zero_self :
    read [.move source source 0] = some (some 0,none,true) := by
  decide +kernel

theorem zero_transfer :
    read [.move source destination 0] = some (none,some 0,true) := by
  decide +kernel

theorem zero_burn :
    read [.burn source 0] = some (none,none,true) := by
  decide +kernel

theorem zero_relocate :
    read [.relocate source destination] = some (none,some 0,true) := by
  decide +kernel

theorem zero_retire :
    read [.relocate source destination,.retire source.definition,.account source.account false] =
      some (none,none,false) := by
  decide +kernel

end Example
end SoraSwap.NativeStored

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeStored.next, `SoraSwap.NativeStored.zero,
      `SoraSwap.NativeStored.balance, `SoraSwap.NativeStored.account,
      `SoraSwap.NativeStored.Example.zero_self, `SoraSwap.NativeStored.Example.zero_transfer,
      `SoraSwap.NativeStored.Example.zero_burn, `SoraSwap.NativeStored.Example.zero_relocate,
      `SoraSwap.NativeStored.Example.zero_retire] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked exact stored balance cells and account presence through every ledger event"
