/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FirstRejection

/-! Synthetic once-issued asset and two accounts. Compare tentative
prefixes with the result of committing each complete batch. -/
namespace SoraSwap.RejectionExamples
open Ledger (State Op Admit run commit allowed)
open FirstRejection (At first first_iff rollback)

def empty : State 2 := ⟨fun _ => .absent,fun _ => 0,fun _ _ => 0⟩
def allow : Admit 2 := fun _ _ => true
def register : Op 2 := ⟨7,.registerOnce⟩
def issue : Op 2 := ⟨7,.mint 0 10⟩
def send : Op 2 := ⟨7,.transfer 0 1 4⟩
def burn : Op 2 := ⟨7,.burn 1 3⟩
def pay : Op 2 := ⟨7,.transfer 1 0 2⟩

def issued := commit allow empty [register,issue]
def reduced := commit allow empty [register,issue,send,burn]

theorem prefixes :
    first allow empty [register] = none ∧
    (commit allow empty [register]).policy 7 = .once ∧
    run allow empty [register,issue] = some issued ∧
    issued.policy 7 = .closed ∧ issued.supply 7 = 10 ∧
    run allow empty [register,issue,send,burn] = some reduced ∧
    reduced.supply 7 = 7 ∧ reduced.balance 7 0 = 6 ∧ reduced.balance 7 1 = 1 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem secondMint :
    first allow empty [register,issue,issue] = some ⟨2,issue,issued⟩ ∧
    allowed issued 7 issue.action = false ∧
    commit allow empty [register,issue,issue] = empty := by
  have hit : At allow empty [register,issue,issue] 2 issue issued := first_iff.mp rfl
  exact ⟨first_iff.mpr hit,rfl,rollback hit⟩

theorem insufficient :
    first allow empty [register,issue,send,burn,pay,issue] = some ⟨4,pay,reduced⟩ ∧
    reduced.balance 7 1 < 2 ∧
    (∀ j, run allow empty ([register,issue,send,burn,pay,issue].take j) = none ↔ 4 < j) ∧
    commit allow empty [register,issue,send,burn,pay,issue] = empty := by
  have hit : At allow empty [register,issue,send,burn,pay,issue] 4 pay reduced :=
    first_iff.mp rfl
  exact ⟨first_iff.mpr hit,by decide,FirstRejection.cutoff hit,rollback hit⟩

def blockTransfer : Admit 2 := fun _ op =>
  match op.action with
  | .transfer .. => false
  | _ => true

theorem hostDenial :
    first blockTransfer empty [register,issue,send] = some ⟨2,send,issued⟩ ∧
    blockTransfer issued send = false ∧ allowed issued 7 send.action = true ∧
    commit blockTransfer empty [register,issue,send] = empty := by
  have hit : At blockTransfer empty [register,issue,send] 2 send issued := first_iff.mp rfl
  exact ⟨first_iff.mpr hit,rfl,rfl,rollback hit⟩

theorem registerAgain :
    first allow issued [register] = some ⟨0,register,issued⟩ ∧
    commit allow issued [register] = issued := by
  have hit : At allow issued [register] 0 register issued := first_iff.mp rfl
  exact ⟨first_iff.mpr hit,rollback hit⟩

theorem secondBurn :
    first allow issued [send,burn,burn] = some ⟨2,burn,reduced⟩ ∧
    commit allow issued [send,burn,burn] = issued := by
  have hit : At allow issued [send,burn,burn] 2 burn reduced := first_iff.mp rfl
  exact ⟨first_iff.mpr hit,rollback hit⟩

end SoraSwap.RejectionExamples
