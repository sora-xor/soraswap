/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SponsorVisibility
import SoraSwap.SponsorCases

/-! Synthetic scale-28 balances. At height eleven the first two
leases reserve three and two units. Their larger usage readings
come from opposite counters. No signing keys or node calls. -/
namespace SoraSwap.SponsorVaultCases

open SponsorLocks (Key Rows Usage locked)
open SponsorMandate (Call Context Program Identity accepts)
open SponsorPayment (Store)
open SponsorVisibility (visible)
open SponsorCases (cell book opening bill host user)
open SigningFiles (Bytes)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

def owner : Identity := ⟨[1],[],[],false,true⟩
def delegate : Identity := ⟨[9],[.manage [1]],[[.transfer [1] [1]]],false,true⟩
def program : Program := ⟨[1],[1],.paused,false⟩
def key : Key := ⟨[2],[1],11⟩
def deposit : Call := ⟨key,.fund,14⟩
def collect : Call := ⟨key,.withdraw,9⟩
def leases : Rows := [some ⟨[2],[1],11,[1],10⟩,some ⟨[2],[1],12,[2],6⟩,
  some ⟨[2],[1],10,[3],20⟩,some ⟨[2],[4],12,[3],20⟩,some ⟨[8],[1],12,[3],20⟩]
def usage : Usage := ⟨fun i => if i == [1] then .quantity 7 else if i == [2] then .missing else .bad,
  fun i => if i == [1] then .quantity 6 else if i == [2] then .quantity 4 else .bad⟩
def context : Context 2 := ⟨FeeCases.layout,owner,id,fun p => if p == [2] then some program else none,
  [0],1,fun a => a == [1],fun _ => true,leases,usage,FeeCases.accept⟩
def empty : Store 2 := ⟨book (cell 0 1 3 2),{opening.ledger with
  balance := fun _ i => if i = 1 then 14 else 0}⟩

theorem permissions :
    accepts {context with identity := delegate} deposit = true ∧
    accepts {context with identity := {delegate with roles := []}} deposit = false ∧
    accepts {context with identity := {delegate with direct := []}} deposit = false ∧
    accepts {context with identity := {delegate with roles := [[.definition [1]]]}} deposit = true ∧
    accepts {context with identity := {delegate with roles := [[.transfer [2] [1]]]}} deposit = false ∧
    accepts {context with identity := delegate} collect = false := by
  decide +kernel

theorem genesis :
    let start := {owner with actor := [9],genesisBlock := true,priorHashes := false}
    visible {context with identity := start} deposit empty = some (some 14,0,14) ∧
    accepts {context with identity := start} collect = false ∧
    accepts {context with identity := {start with priorHashes := true}} deposit = false := by
  decide +kernel

theorem lifecycle :
    let stage : Program → Context 2 := fun g => {context with program := fun _ => some g}
    accepts (stage {program with life := .active}) collect = false ∧
    accepts (stage {program with life := .staged}) collect = false ∧
    accepts (stage {program with scheduled := true}) collect = false ∧
    accepts (stage {program with life := .closing}) collect = true ∧
    accepts (stage {program with life := .closing}) deposit = false ∧
    accepts (stage {program with life := .closed}) collect = false ∧
    accepts (stage {program with payout := [9]}) collect = false ∧
    accepts {context with registered := fun _ => false} collect = false := by
  decide +kernel

theorem locks :
    locked key usage leases = some 5 ∧
    locked {key with height := 12} usage leases = some 2 ∧
    locked {key with height := 13} usage leases = some 0 ∧
    locked key usage (leases ++ [none]) = none ∧
    locked key {usage with settled := fun _ => .bad} leases = none ∧
    locked key {usage with executed := fun _ => .quantity 11} leases = none := by
  decide +kernel

theorem boundaries :
    visible context collect opening = some (some 5,5,9) ∧
    visible context {collect with amount := 10} opening = none ∧
    visible context {collect with amount := 0} opening = none ∧
    visible context {collect with amount := 15,key := {key with height := 13}} opening = none ∧
    visible context {collect with amount := 14,key := {key with height := 13}} opening =
      some (none,0,14) ∧
    visible {context with authorize := fun _ _ => false} collect opening = none ∧
    visible context deposit opening = none := by
  decide +kernel

def roundTrip : Option (Store 2) := do
  let start ← SponsorVault.execute {context with identity := delegate} deposit empty
  let paid ← SponsorPayment.post host user start bill
  SponsorVault.execute context {collect with amount := 5,key := {key with height := 13}} paid

theorem cycle :
    roundTrip.map (fun s => ((s.book [2] [1]).vault,(s.book [2] [1]).spent (.user 1 [1]),
      s.ledger.balance (FeeCases.index [1]) 0,s.ledger.balance (FeeCases.index [1]) 1,
      s.ledger.supply (FeeCases.index [1]))) = some (0,11,0,11,11) := by
  decide +kernel

end SoraSwap.SponsorVaultCases
