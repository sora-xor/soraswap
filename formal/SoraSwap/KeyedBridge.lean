/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.KeyedReceipt
import SoraSwap.BridgeStorageJournal

/-! Check the retired message in its storage journal context. Other
transactions may precede or follow it. The parent and result must come
from one block. Isolating the delivery within the block requires a
complete ordered capture anchored to that execution. -/
namespace SoraSwap.KeyedBridge
open KeyedImage (Extract storage)
open KeyedWorld (World)
open KeyedReceipt (Cut Anchored)
open StatePoint (Store Proof read)
open StateJournal (Event Image Valid opening)
open StateRoot (Bytes)
open BridgeStorageWire (Scope reserve consumed address)
open BridgeStorageJournal (keys events Recorded)
open BridgeStorageDelta (Patch)

structure Block where
  initial : Extract
  final : Extract
  front : List Event
  back : List Event

def Block.enter (b : Block) := b.front.foldl StateJournal.apply b.initial.image

def values (ps : List Proof) : Image := fun k => (opening ps k).join

def journal (b : Block) (g : Scope) (ps : List Proof) (q : Patch) :=
  b.front ++ (events (keys g) (values ps) q ++ b.back)

def check (cut : Cut) (b : Block) (g : Scope) (ps : List Proof) (q : Patch) :=
  KeyedDelta.check cut.pin.schema cut.parent cut.result storage b.initial b.final
    (journal b g ps q)

def Safe (cut : Cut) (b : Block) (s t : World) :=
  Anchored cut s t ∧ KeyedPages.Safe cut.pin.schema s b.initial.pages ∧
    KeyedPages.Safe cut.pin.schema t b.final.pages

structure Applied (s t : World) (b : Block) (g : Scope) (db : Store)
    (ps : List Proof) (q : Patch) : Prop where
  verified : KeyedDelta.Verified storage s t b.initial b.final (journal b g ps q)
  observed : ∀ k ∈ keys g, b.enter k = read db k
  exit : b.final.image = b.back.foldl StateJournal.apply (q.stage b.enter)
  unrelated : ∀ k, k ∉ KeyedDelta.writes b.front → k ∉ KeyedDelta.writes b.back →
    k ≠ q.lockPath → k ≠ q.messagePath → b.final.image k = b.initial.image k

variable {g : Scope} {ps : List Proof} {q : Patch} {s t : World} {db : Store}
  {b : Block} {cut : Cut} {k : Bytes}

theorem needed {ks : List Bytes} :
    k ∈ StateJournal.needed (ks.map (fun p => Event.get p none)) ↔ k ∈ ks := by
  induction ks with
  | nil => simp [StateJournal.needed]
  | cons x xs ih =>
    by_cases h : k = x
    · simp [StateJournal.needed,h]
    · simp [StateJournal.needed,h,ih]

theorem served (ks : List Bytes) (old : Image) (actual : Image)
    (ok : Valid actual (events ks old q)) :
    (∀ p ∈ ks, actual p = old p) ∧
    (events ks old q).foldl StateJournal.apply actual = q.stage actual := by
  induction ks with
  | nil => exact ⟨by simp,rfl⟩
  | cons x xs ih =>
    have first : actual x = old x := ok [] (.get x (old x)) (events xs old q) rfl
    have rest : Valid actual (events xs old q) :=
      StateHistory.portion (before := [.get x (old x)]) (s := actual) ok
    obtain ⟨same,last⟩ := ih rest
    refine ⟨?_,last⟩
    intro p mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact first
    · exact same p tail

theorem checked (recorded : Recorded g db ps q) (safe : Safe cut b s t)
    (ok : check cut b g ps q = true) : Applied s t b g db ps q := by
  have all := KeyedReceipt.tables safe.1 KeyedImage.faithful safe.2.1 safe.2.2 ok
  have valid : Valid b.enter (events (keys g) (values ps) q) :=
    StateHistory.head (after := b.back) (StateHistory.portion (before := b.front) all.reads)
  obtain ⟨same,exit⟩ := served _ _ _ valid
  have final : b.final.image = b.back.foldl StateJournal.apply (q.stage b.enter) := by
    rw [all.applied,journal,List.foldl_append,List.foldl_append,← exit]
    rfl
  refine ⟨all,?_,final,?_⟩
  · intro k mem
    have sel : k ∈ BridgeStorageReads.paths g := needed.mpr mem
    rw [same k mem,values,BridgeStoragePrivacy.projection recorded.1,ite_eq_left sel]
    rfl
  · intro k left right lock mark
    rw [final,KeyedDelta.untouched _ right]
    simp only [Patch.stage,Patch.events,List.foldl_cons,List.foldl_nil,StateJournal.apply,
      Event.write,StateJournal.update,ite_eq_right mark,ite_eq_right lock]
    exact KeyedDelta.untouched _ left

theorem selected {f : BridgeStorageWire.Field} {i : Nat}
    (mem : i ∈ BridgeStorageWire.reads) (src : BridgeStorageWire.source i = some f)
    (loc : address g f = some k) : k ∈ keys g :=
  List.mem_filterMap.mpr ⟨i,mem,by rw [BridgeStorageReads.path,src]; exact loc⟩

theorem closing {n : Nat} {p : BridgeRetirement.Permit n} {a z : BridgeRetirement.Book n}
    (effect : BridgeStorageEffect.Effect g p a z db q)
    (applied : Applied s t b g db ps q)
    (keep : q.lockPath ∉ KeyedDelta.writes b.back)
    (retain : q.messagePath ∉ KeyedDelta.writes b.back) :
    StateCell.decode g.codec reserve.slot (b.enter q.lockPath) =
      some (some (.quantity (a.cash.locked p.key))) ∧
    BridgeStorageTerms.zero (StateCell.decode g.codec consumed.slot (b.enter q.messagePath)) ∧
    StateCell.decode g.codec reserve.slot (b.final.image q.lockPath) =
      some (some (.quantity (z.cash.locked p.key))) ∧
    StateCell.decode g.codec consumed.slot (b.final.image q.messagePath) =
      some (some (.integer 1)) ∧ b.final.image q.messagePath = q.stage (read db) q.messagePath := by
  obtain ⟨lock,mark,bal,fresh,_,_,_,qty,used,_⟩ := effect
  have lockAt := selected (i := 1216) (by decide) rfl lock
  have markAt := selected (i := 1710) (by decide) rfl mark
  rw [applied.observed _ lockAt,applied.observed _ markAt,applied.exit,
    KeyedDelta.untouched _ keep,KeyedDelta.untouched _ retain]
  have replace (key : Bytes) (same : b.enter key = read db key) :
      q.stage b.enter key = q.stage (read db) key := by
    simp [Patch.stage,Patch.events,StateJournal.apply,Event.write,StateJournal.update,same]
  rw [replace _ (applied.observed _ lockAt),replace _ (applied.observed _ markAt)]
  exact ⟨bal,fresh,qty,used,rfl⟩

end SoraSwap.KeyedBridge
