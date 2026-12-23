/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeRetirementBatch

/-! One local retirement shared by the signed request decoder and the
native retry example. Two keys have obligations against the same vault. -/
namespace SoraSwap.BridgeVaultExample
open BridgeRetirement (Permit Item Book review)
open Settlement (Registry Controls initial record settle)

def payout : BridgeClaims.Payout := ⟨56,7,3,10^9,41,42,7,10^9⟩
def permit : Permit 3 := ⟨payout,4,1,0,1,0⟩
def registry : Registry 3 := ⟨fun path => if path = 2 then 1 else 0,fun _ => 10,
    fun _ => 1,fun _ => 0⟩
def controls : Controls 3 := ⟨fun path => decide (path ≤ 2),fun _ => true,fun _ => false,0⟩
def item : Item 3 := ⟨payout,⟨1,4,BridgeClaims.units payout,.receive 0 1⟩,controls,fun _ _ => false⟩
def unit := 10^28
def balances : Ledger.State 3 :=
  ⟨fun a => if a = 10 then .closed else .absent,
   fun a => if a = 10 then 3 * unit else 0,
   fun a i => if a = 10 ∧ i = 1 then 3 * unit else 0⟩
def opening : Book 3 :=
  ⟨{initial balances with locked := fun k => if k = 0 then 2 * unit else if k = 1 then unit else 0},[]⟩
def closing : Book 3 :=
  ⟨record registry opening.cash item.call opening.cash.ledger,[56]⟩

theorem funded : Ledger.Backed opening.cash.ledger := by
  intro a
  by_cases hit : a = 10
  · subst a; decide +kernel
  · simp [opening,initial,balances,hit]; rfl

theorem posted :
    review (settle registry) registry 10 opening [permit] [item] = (closing,true) :=
  rfl

theorem second :
    review (settle registry) registry 10 closing [permit] [item] = (closing,false) :=
  rfl

theorem allocation :
    closing.cash.locked 0 = unit ∧ closing.cash.locked 1 = unit ∧
    closing.cash.ledger = opening.cash.ledger :=
  ⟨rfl,rfl,rfl⟩

end SoraSwap.BridgeVaultExample
