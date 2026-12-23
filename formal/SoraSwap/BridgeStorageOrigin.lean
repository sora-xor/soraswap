/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeStorageAudit
import SoraSwap.BridgeRecipient

/-! Recover the bytes from the opened KRV1 records. Express the guest's
comparison inputs using those bytes, including both absence cases. -/
namespace SoraSwap.BridgeStorageOrigin
open BridgeStorageWire (Scope Field source address)
open BridgeStorageReads (data)
open BridgeStorageTerms (required zero scope resolve localRoute)
open BridgeStorageAudit (Evidence)
open StatePoint (Store Proof read)
open CodeC10Cells (actual)
open StateRoot (Bytes)
open StateCell (Codec)
open BridgePosted (Manager)
open AssetInstruction (Resolution)
open BridgeRetirement (Permit)
open CodeC10GuestCalls (Invocation)

variable {n : Nat} {m : Manager n} {r : Resolution n} {p : Permit n} {c : Codec}
  {coin : String} {locked : Nat} {db : Store} {proofs : List Proof} {j : Invocation}
  {patch : BridgeStorageDelta.Patch} {encode : Fin n → Bytes} {g : Scope} {i : Nat}

def Missing (g : Scope) (db : Store) (i : Nat) :=
  ∃ f k, source i = some f ∧ address g f = some k ∧ read db k = none

def Present (g : Scope) (db : Store) (i : Nat) (kind : AssetABI.Kind) (atom : Bytes) :=
  ∃ f k, source i = some f ∧ address g f = some k ∧
    read db k = some (StateRecord.pack (StateRecord.Shape.scalar kind).digest [atom])

def Inputs (g : Scope) (db : Store) (treasury vault : Fin n) (raw : Bytes) :=
  (Missing g db 1160 ∨
    Present g db 1160 .integer (NumericFrame.envelope ⟨.integer,0,0⟩)) ∧
  (Present g db 4097 .account raw ∨
    Missing g db 4097 ∧ treasury = vault ∧ Present g db 4115 .account raw)

theorem domain (ok : zero (data g (actual db) i)) :
    Missing g db i ∨ Present g db i .integer (NumericFrame.envelope ⟨.integer,0,0⟩) := by
  rcases ok with missing|hit
  · exact Or.inl (BridgeStorageReads.absent missing)
  obtain ⟨f,k,atom,src,addr,raw,kind,typed⟩ := BridgeStorageReads.record hit
  obtain ⟨⟨t,m,s⟩,valid,eq,value,rfl,_⟩ := typed.scalar .integer rfl
  have sc : s = 0 := valid.2.2.1 eq
  change t = .integer at eq
  subst t
  have num : m = 0 := AssetValues.Value.integer.inj value
  subst m s
  rw [← kind] at raw
  exact .inr ⟨f,k,src,addr,raw⟩

theorem account {who : Fin n}
    (directory : BridgeRecipient.Directory g.codec.profile g.codec.network r encode)
    (ok : resolve r (data g (actual db) i) = some who) :
    Present g db i .account (encode who) := by
  unfold resolve at ok
  split at ok
  · rename_i name hit
    obtain ⟨f,k,atom,src,addr,raw,kind,typed⟩ := BridgeStorageReads.record hit
    obtain ⟨id,valid,acc,text,_,rfl,_⟩ := typed.literal .account rfl
    have exact := directory id valid acc who (by rw [text]; exact ok)
    rw [← kind,← exact] at raw
    exact ⟨f,k,src,addr,raw⟩
  · contradiction

theorem origin (directory : BridgeRecipient.Directory c.profile c.network r encode)
    (ok : Evidence c m r p coin locked db proofs j patch) :
    Inputs (scope c m p coin) db m.treasury p.vault (encode p.vault) := by
  have typed := ok.2.2.1
  obtain ⟨_,vault,home,_⟩ := localRoute typed
  obtain ⟨_,_,_,_,_,_,_,_,_,_,treasury,_⟩ := typed
  refine ⟨domain home,?_⟩
  rcases vault with route|⟨absent,eq⟩
  · exact Or.inl (account directory route)
  · rw [eq] at treasury
    exact Or.inr ⟨BridgeStorageReads.absent absent,eq,account directory treasury⟩

end SoraSwap.BridgeStorageOrigin
