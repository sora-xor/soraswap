/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.KeyedDefinition
import SoraSwap.KeyedReceipt
import SoraSwap.EffectAudit

/-! Check both native tables for every asset in a signed journal and
preserve every raw row outside its selected domain. The typed directory
comes from the native schema owner. Account
indices include their partitions. Quantities are parsed from bare bytes. -/
namespace SoraSwap.KeyedAssets
open KeyedWorld (World)
open KeyedReceipt (Cut Anchored)
open KeyedImage (Extract balances definitions Represents)
open StateRoot (Bytes)
open Ledger (State Asset Policy)
open AssetHistory (Journal Reconciled)
open MultiSigner (Step ledger Directory)
open SignerTimeline (Population)

structure Registry (n : Nat) where
  wallet : Asset → Fin n → Bytes
  definition : Asset → Bytes

structure Tables where
  cash : Extract
  assets : Extract

structure Checkpoint where
  initial : Tables
  final : Tables

variable {n : Nat}

def Tables.checked (schema expected : StateRoot.Word) (t : Tables) :=
  KeyedImage.check schema expected balances t.cash &&
  KeyedImage.check schema expected definitions t.assets

def Tables.Safe (schema : StateRoot.Word) (db : World) (t : Tables) :=
  KeyedPages.Safe schema db t.cash.pages ∧ KeyedPages.Safe schema db t.assets.pages

def Tables.Authentic (db : World) (t : Tables) :=
  Represents balances db t.cash.image ∧ Represents definitions db t.assets.image

def supply (key : Bytes) (v : Option Bytes) :=
  (KeyedDefinition.current key v).map fun x => (x.policy,x.quantity)

def stable (r : Registry n) (b : Checkpoint) (a : Asset) :=
  let k := r.definition a
  KeyedDefinition.unchanged k (b.initial.assets.image k) (b.final.assets.image k)

def Covered (r : Registry n) (t : Tables) (s : State n) (a : Asset) :=
  supply (r.definition a) (t.assets.image (r.definition a)) = some (s.policy a,s.supply a) ∧
  ∀ i : Fin n, KeyedQuantity.balance (t.cash.image (r.wallet a i)) = some (s.balance a i)

def agrees (r : Registry n) (t : Tables) (s : State n) (a : Asset) :=
  decide (supply (r.definition a) (t.assets.image (r.definition a)) = some (s.policy a,s.supply a)) &&
  (List.finRange n).all fun i =>
    decide (KeyedQuantity.balance (t.cash.image (r.wallet a i)) = some (s.balance a i))

def outside (x y : Extract) (permitted : List Bytes) :=
  (x.cells ++ y.cells).all fun cell =>
    decide (cell.1 ∈ permitted ∨ x.image cell.1 = y.image cell.1)

def selected (js : Journal n) := (js.map (fun x => x.2.asset)).eraseDups

def wallets (r : Registry n) (js : Journal n) :=
  (selected js).flatMap fun a => (List.finRange n).map (r.wallet a)

def names (r : Registry n) (js : Journal n) := (selected js).map r.definition

def balanceKeys (r : Registry n) (js : Journal n) :=
  js.flatMap fun e =>
    let key := r.wallet e.2.asset
    match e.2.action with
    | .transfer i j _ => [key i,key j]
    | .mint i _ | .burn i _ => [key i]
    | .registerOnce => []

def supplyKeys (r : Registry n) (js : Journal n) :=
  js.filterMap fun e =>
    match e.2.action with
    | .transfer .. => none
    | _ => some (r.definition e.2.asset)

def check (cut : Cut) (r : Registry n) (b : Checkpoint) (s t : State n) (js : Journal n) :=
  b.initial.checked cut.pin.schema cut.parent && b.final.checked cut.pin.schema cut.result &&
  decide ((wallets r js).Nodup ∧ (names r js).Nodup) &&
  outside b.initial.cash b.final.cash (balanceKeys r js) &&
  outside b.initial.assets b.final.assets (supplyKeys r js) &&
  (selected js).all fun a => stable r b a && agrees r b.initial s a && agrees r b.final t a

def Safe (cut : Cut) (s t : World) (b : Checkpoint) :=
  Anchored cut s t ∧ b.initial.Safe cut.pin.schema s ∧ b.final.Safe cut.pin.schema t

structure Verified (r : Registry n) (b : Checkpoint) (s t : State n) (js : Journal n)
    (first last : World) : Prop where
  opening : b.initial.Authentic first
  closing : b.final.Authentic last
  distinct : (wallets r js).Nodup ∧ (names r js).Nodup
  otherBalances : ∀ k, k ∉ balanceKeys r js → b.initial.cash.image k = b.final.cash.image k
  otherDefinitions : ∀ k, k ∉ supplyKeys r js → b.initial.assets.image k = b.final.assets.image k
  quantities : ∀ entry ∈ js, stable r b entry.2.asset = true ∧
    Covered r b.initial s entry.2.asset ∧ Covered r b.final t entry.2.asset

variable {cut : Cut} {r : Registry n} {b : Checkpoint} {s t : State n} {js : Journal n}
  {first last : World} {a : Asset}

theorem unchanged {x y : Extract} {allowed : List Bytes} (ok : outside x y allowed = true)
    (k : Bytes) (other : k ∉ allowed) : x.image k = y.image k := by
  by_cases hit : k ∈ (x.cells ++ y.cells).map Prod.fst
  · obtain ⟨c,mem,rfl⟩ := List.mem_map.mp hit
    exact (of_decide_eq_true (List.all_eq_true.mp ok c mem)).resolve_left other
  · simp only [List.map_append,List.mem_append,not_or] at hit
    rw [KeyedDelta.absent hit.1,KeyedDelta.absent hit.2]

theorem projected {x : Tables} (ok : agrees r x s a = true) : Covered r x s a := by
  simp only [agrees,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  exact ⟨ok.1,fun i => ok.2 i (by simp)⟩

theorem checked (safe : Safe cut first last b) (ok : check cut r b s t js = true) :
    Verified r b s t js first last := by
  obtain ⟨⟨l,h⟩,⟨left,defs⟩,⟨right,supplyRows⟩⟩ := safe
  simp only [check,Tables.checked,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,l,h] at ok
  obtain ⟨⟨⟨⟨⟨⟨x,y⟩,z,w⟩,distinct⟩,wallet⟩,defn⟩,amounts⟩ := ok
  refine ⟨⟨KeyedImage.checked (KeyedImage.plain _) left x,
      KeyedImage.checked (KeyedImage.plain _) defs y⟩,
    ⟨KeyedImage.checked (KeyedImage.plain _) right z,
      KeyedImage.checked (KeyedImage.plain _) supplyRows w⟩,
    distinct,unchanged wallet,unchanged defn,?_⟩
  intro e mem
  have touched : e.2.asset ∈ selected js := by
    simp only [selected,List.mem_eraseDups]
    exact List.mem_map.mpr ⟨e,mem,rfl⟩
  obtain ⟨⟨unchanged,prior⟩,last⟩ := amounts _ touched
  exact ⟨unchanged,projected prior,projected last⟩

end SoraSwap.KeyedAssets
