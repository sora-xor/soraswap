/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10MovePrivacy

/-! Synthetic wallet and disclosure checks spanning both helper families.
The calls below form a projection test, independent of any public route. -/
namespace SoraSwap.CodeC10MoveChecks
open CodeC10Moves (Bundle run commit)
open CodeMoveSpec (Call Kind Host)
open CodeC10MovePrivacy (observe)
open CodeC10Policy (Loaded)

def unit := 10^28

def opening : Ledger.State 3 where
  policy a := if a = 7 then .closed else .absent
  supply a := if a = 7 then 15 * unit else 0
  balance a i := if a = 7 ∧ i = 0 then 15 * unit else 0

def host : Host := ⟨7,7,(· == "pool"),(· == "pool"),fun _ => some 7,
  fun z => some (z.toNat * unit)⟩

def row (k : Kind) : Call 3 := ⟨k,0,1,7,unit,"pool",1⟩
def all := CodeMoveSpec.kinds.map row
def allow : Ledger.Admit 3 := fun _ _ => true
def partialGrant : Ledger.Admit 3 := fun l _ => decide (l.balance 7 0 > unit)
def noAsset := {host with market := fun _ => none}
def noAmount := {host with convert := fun _ => none}

variable {files : List Loaded}

def Paid (files : List Loaded) :=
  ∃ t, run files allow host opening all = some t ∧ t.supply 7 = 15 * unit ∧
    t.balance 7 0 = 0 ∧ t.balance 7 1 = 15 * unit ∧ t.balance 7 2 = 0

def Refused (files : List Loaded) :=
  (run files partialGrant host opening (all.take 14)).isSome = true ∧
  run files partialGrant host opening all = none ∧ commit files partialGrant host opening all = opening ∧
  run files allow noAsset opening all = none ∧ run files allow noAmount opening all = none ∧
  run files allow host opening (all ++ [row .seed]) = none

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem complete (ok : Bundle files) : Paid files := by
  simp only [Paid,CodeC10Moves.realized ok]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩

theorem denied (ok : Bundle files) : Refused files := by
  simp only [Refused,CodeC10Moves.realized ok,CodeC10Moves.exact_commit ok]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def Errors (files : List Loaded) :=
  observe files noAsset (row .margin) = some (.inr ⟨.margin,.aborted 17 15,
    [.lookup 24 (some "pool"),.lookup 21 (some "pool"),.lookup 24 (some "pool"),
     .allocate,.table 17]⟩) ∧
  observe files noAmount (row .perps) = some (.inr ⟨.perps,.aborted 25 1627965731,
    [.account 0,.account 1,.whole 1,.convert,.allocate,.table 25]⟩) ∧
  observe files host {row .seed with destination := 0} =
    some (.inr ⟨.seed,.returned,[.account 0,.account 0]⟩) ∧
  observe files host {row .options with quantity := 0} =
    some (.inr ⟨.options,.returned,[]⟩)

theorem visible (ok : Bundle files) : Errors files := by
  simp only [Errors,CodeC10MovePrivacy.observed ok]
  exact ⟨rfl,rfl,rfl,rfl⟩

end SoraSwap.CodeC10MoveChecks
