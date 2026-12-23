/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EventPrivacy
import SoraSwap.EventVectors

/-! Synthetic balance partitions. The registration checks exercise only
fields compared by the model. Native originals are in EventVectors. -/
namespace SoraSwap.EventChecks
open StateRoot (Bytes)
open AssetEmission (Rules)
open KeyedAssets (Tables Checkpoint)
open EventProjection (Indexed)
open EventJournal (atPositions)
open Ledger (State Op)
open EventVectors (units source destination assetId transfer rows)

set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

def entry : AssetAccess.Entry := ⟨"test",true,.assetOps,.write .transfer⟩
def ops (xs : List (Op 2)) : AssetHistory.Journal 2 := xs.map (entry, ·)
def key (i : Fin 2) : Bytes := if i = 0 then [11] else [12]
def zero : Bytes := [4,0,0,0,0,4,0,0,0,0]
def field (k : UInt8) := [k,0,0,0]

def definition (aliasField : Bytes) (policy : UInt8) :=
  KeyedDefinition.pack [[7],[],[],aliasField,[],field policy,[],[],field 0,[],[4],zero,[]]

def rules : Rules 2 :=
  ⟨⟨fun _ => key,fun _ => [7]⟩,fun _ => some [10],fun _ => definition [1,9] 1,
   fun _ => [4],fun _ i => [i.val.toUInt8],fun raw =>
     if raw = [0] then some [11] else if raw = [1] then some [12] else none⟩

def index : EventIdentity.Index 2 :=
  ⟨fun k => if k = [7] then some 7 else none,fun k =>
    if k = [11] then some (7,0) else if k = [12] then some (7,1) else none⟩

def empty : Tables := ⟨⟨[],[]⟩,⟨[],[]⟩⟩
def last : Tables := ⟨⟨[],[]⟩,⟨[],[([7],definition [0] 2)]⟩⟩
def absent : State 2 := ⟨fun _ => .absent,fun _ => 0,fun _ _ => 0⟩
def actions : List (Op 2) :=
  [⟨7,.registerOnce⟩,⟨7,.mint 0 5⟩,⟨7,.transfer 0 1 5⟩,⟨7,.burn 1 5⟩]
def group (start : Nat) (es : List (EventProjection.Effect Nat)) :=
  atPositions start (es.map (EventProjection.Item.mk (some [10])))

def registration := group 0 [.registered [7] (definition [1,9] 1)]
def issuance := group 2 [.created [11] 0,.total [7] 5,.added [0] 5,.closed [7] 5 [4]]
def payment := group 7 [.created [12] 0,.removed [11] 5,.added [12] 5,.transferred [11] [12] 5]
def destruction := group 11 [.total [7] 0,.removed [1] 5]
def emitted := registration ++ issuance ++ payment ++ destruction

def check (es : List Indexed) :=
  EventJournal.check rules ⟨empty,last⟩ absent (ops actions) es

theorem allKinds :
    check emitted = true ∧
    EventIdentity.check rules.keys index (ops actions) = true ∧
    EventIdentity.decode index rules.resolve emitted = some actions ∧
    EventPrivacy.total 7 0 actions = ⟨5,5⟩ ∧ EventPrivacy.total 7 1 actions = ⟨5,5⟩ ∧
    EventPrivacy.total 8 1 actions = ⟨0,0⟩ := by decide +kernel

theorem altered :
    check [] = false ∧ check (emitted ++ destruction) = false ∧
    check (registration ++ issuance.drop 1 ++ payment ++ destruction) = false ∧
    check (registration ++ issuance.take 3 ++ payment ++ destruction) = false ∧
    check (registration ++ issuance ++ payment.reverse ++ destruction) = false ∧
    check (emitted.set 4 ⟨5,some [10],.closed [7] 5 [9]⟩) = false ∧
    check (emitted.set 2 ⟨3,some [10],.total [7] 6⟩) = false ∧
    check (emitted.set 7 ⟨10,some [10],.added [12] 5⟩) = false ∧
    check (emitted.set 7 ⟨9,none,.added [12] 5⟩) = false ∧
    check (emitted.set 8 ⟨10,some [10],.transferred [12] [11] 5⟩) = false ∧
    EventIdentity.decode index rules.resolve
      (emitted.set 7 ⟨9,some [10],.added [12] 4⟩) = none := by decide +kernel

theorem lifecycle :
    EventJournal.check rules ⟨empty,empty⟩ absent [] [] = true ∧
    EventJournal.check rules ⟨empty,empty⟩ absent [] emitted = false ∧
    EventJournal.check rules ⟨empty,empty⟩ absent (ops actions) emitted = false ∧
    EventJournal.check rules ⟨empty,{last with cash := ⟨[],[([11],zero)]⟩}⟩ absent
      (ops actions) emitted = false ∧
    AssetEmission.creation [7] (definition [1,9] 1) (some (definition [1,9] 2)) = false ∧
    AssetEmission.creation [7] (definition [1,9] 0) (some (definition [0] 2)) = false ∧
    EventJournal.check {rules with resolve := fun _ => some [11]} ⟨empty,last⟩ absent
      (ops actions) emitted = false ∧
    EventIdentity.check rules.keys {index with wallet := fun _ => some (7,1)}
      (ops actions) = false := by decide +kernel

def ten : Bytes := [5,1,0,0,0,1,4,27,0,0,0]
def twenty : Bytes := [5,1,0,0,0,2,4,27,0,0,0]
def supply := KeyedDefinition.pack
  [[7],[],[],[0],[],field 0,[],[],field 0,[],[4],twenty,[]]
def both : Tables := ⟨⟨[],[([11],ten),([12],ten)]⟩,⟨[],[([7],supply)]⟩⟩
def funded : State 2 := ⟨fun _ => .unlimited,fun _ => 20,fun _ _ => 10⟩
def roundTrip := ops [⟨7,.transfer 0 1 5⟩,⟨7,.transfer 1 0 5⟩]
def first := group 0 [.removed [11] 5,.added [12] 5,.transferred [11] [12] 5]
def second := group 4 [.removed [12] 5,.added [11] 5,.transferred [12] [11] 5]

theorem cancellation :
    KeyedAssets.agrees rules.keys both funded 7 = true ∧
    EventJournal.check rules ⟨both,both⟩ funded roundTrip (first ++ second) = true ∧
    EventJournal.check rules ⟨both,both⟩ funded [] (first ++ second) = false ∧
    EventJournal.check rules ⟨both,both⟩ funded roundTrip [] = false ∧
    EventJournal.check rules ⟨both,both⟩ funded roundTrip (first ++ first) = false ∧
    EventJournal.check rules ⟨both,both⟩ funded roundTrip (second ++ first) = false := by
  decide +kernel

def nativeRules : Rules 2 :=
  {rules with
    keys := ⟨fun _ i => if i = 0 then source else destination,fun _ => assetId⟩
    domain := fun _ => none}
def nativeIndex : EventIdentity.Index 2 :=
  ⟨fun _ => some 7,fun w =>
    if w = source then some (7,0) else if w = destination then some (7,1) else none⟩

theorem nativeStatement :
    EventPrivacy.read nativeIndex nativeRules 7 0 transfer = some ⟨units,0⟩ ∧
    EventPrivacy.read nativeIndex nativeRules 7 1 transfer = some ⟨0,units⟩ ∧
    EventPrivacy.read nativeIndex nativeRules 8 0 transfer = some ⟨0,0⟩ := by
  simp only [EventPrivacy.read,EventVectors.direct,bind,Option.bind_some]
  decide +kernel

end SoraSwap.EventChecks
