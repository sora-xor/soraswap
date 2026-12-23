/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.GrantAccount

/-! Global AssetId in the ordinary principal profile. Retain the bare
account encoding, definition and explicit scope discriminant together.
A checked read consumes the whole wallet identifier. -/
namespace SoraSwap.GrantWallet
open StateRoot (Bytes)
open CompactField (split pack)
open GrantAccount (encode)
open I105.Projection (valid)
open Ledger (Asset Op)

def global (id definition : Bytes) :=
  pack (encode id) ++ (pack definition ++ pack [0,0,0,0])

def read (definition raw : Bytes) : Option Bytes :=
  let id := (split raw).1.drop 8
  if valid id && decide (definition.length = 32 ∧ global id definition = raw) then some id
  else none

variable {id other raw definition alt : Bytes} {n : Nat}

theorem small (ok : valid id = true) : (encode id).length < 16384 := by
  rw [encode,List.length_append,NoritoChecksum.length,(I105.bounds ok).1]
  decide

theorem exact : read definition raw = some id ↔
    valid id = true ∧ definition.length = 32 ∧ global id definition = raw := by
  constructor
  · unfold read
    dsimp only
    split
    · rename_i yes
      intro eq
      cases eq
      simpa only [Bool.and_eq_true,decide_eq_true_eq] using yes
    · intro eq; contradiction
  · rintro ⟨ok,size,rfl⟩
    simp only [read,global,CompactField.separated (small ok),GrantAccount.strip,ok,size]
    simp

theorem unique (one : read definition raw = some id) (two : read alt raw = some other) :
    id = other ∧ definition = alt := by
  obtain ⟨a,len,h⟩ := exact.mp one
  obtain ⟨b,size,k⟩ := exact.mp two
  have same := h.trans k.symm
  have parts := CompactField.distinct (small a) (small b) same
  exact ⟨GrantAccount.injective parts.1,(CompactField.distinct
    (by omega : definition.length < 16384) (by omega : alt.length < 16384) parts.2).1⟩

/-- All affected keys, including both endpoints on a self-transfer. -/
def touched (o : Op n) : List (Fin n) :=
  match o.action with
  | .transfer i j _ => [i,j]
  | .mint i _ | .burn i _ => [i]
  | .registerOnce => []

def charged (o : Op n) : Option (Fin n) :=
  match o.action with
  | .transfer i _ _ | .burn i _ => some i
  | _ => none

def debit (raw : QuantityFact.Fact Bytes) : Option Bytes :=
  match raw.change with
  | .transfer a _ | .burn a _ _ => some a.id
  | _ => none

theorem included {o : Op n} {i : Fin n} (hit : charged o = some i) : i ∈ touched o := by
  cases o with
  | mk a act =>
    cases act <;> simp [charged,touched] at hit ⊢ <;> simp [hit]

theorem debited {o : Op n} {i : Fin n} {r : KeyedAssets.Registry n} {s t : Ledger.State n}
    {b : QuantityLifecycle.Tables} {plan : QuantitySource.Plan} {e : QuantitySource.Entry}
    {j : Nat} {raw : QuantityFact.Fact Bytes} {fact : QuantityFact.Fact Nat}
    (paid : QuantityTape.Paid r b plan e s t o j raw fact)
    (hit : charged o = some i) : debit raw = some (r.wallet o.asset i) := by
  obtain ⟨move,_⟩ := PurposeEffect.exact paid
  cases o with
  | mk a act =>
    cases act <;> simp [charged] at hit
    all_goals
      subst i
      cases h : raw.change <;>
        simp [debit,PurposeEffect.decode,PurposeEffect.extract,EventRecovery.move,h] at move ⊢ <;>
        obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp move <;> simp at eq <;> grind

end SoraSwap.GrantWallet
