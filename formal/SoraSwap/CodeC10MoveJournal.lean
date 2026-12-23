/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10MovePrivacy
import SoraSwap.CodeC10Exposure
import SoraSwap.CodeMoveJournal

/-!
Recover each individual helper payment from its four approved operands.
The writer and instruction belong to the indexed event's own image.
The market key and pre-conversion integer are explicit replay inputs.
-/
namespace SoraSwap.CodeC10MoveJournal
open CodeMoveSpec
open CodeC10Policy (Loaded)
open CodeC10Moves (Bundle common dispatch run)
open CodeMoveJournal (recover Compatible recorded)
open CodeC10Events (Event Valid)
open CodeC10Receipt (Witness)
open Ledger (Op State Admit)
open AssetOperands (fields)

variable {n i : Nat} {α : Type} {files : List Loaded} {e : Event α String}
  {env : SourceBatch.Inputs n} {t : AssetIntent.Ticket} {b : AssetBinding.Binding}
  {site : AssetPath.Site} {o : Op n} {auth : Admit n} {s u : State n}
  {card : CodeCatalog.Card}

def owner (k : Kind) :=
  match common k with
  | some j => (CodeC10Guarded.site j).owner
  | none => (CodeC10Special.site k).owner

def pc (k : Kind) :=
  match common k with
  | some j => (CodeC10Guarded.site j).entry + 53
  | none => (CodeC10Special.site k).transfer

def row (a : CodeCatalog.Card) :=
  (a.name,a.owner,a.pc,a.ordinal,a.op,CodeC10Helper.params a,a.terms)

def key (k : Kind) :=
  (k.name,owner k,pc k,0,AssetAccess.Op.transfer,k.params,k.terms)

def Image (x : Loaded) (k : Kind) : Prop :=
  match common k with
  | some j => CodeC10Guarded.Verified x.file j
  | none => CodeC10Special.Verified x.file k

set_option synthInstance.maxSize 512
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000 in
theorem catalog :
    (CodeC10Catalog.book.filter CodeC10Helper.helper).map row = kinds.map key ∧
    (kinds.map Kind.name).Nodup := by decide +kernel

theorem select (ok : Bundle files) (valid : Valid files e)
    (helper : CodeC10Helper.helper e.card = true) :
    ∃ k, row e.card = key k ∧ Image e.image k := by
  obtain ⟨mem,own⟩ := CodeC10Entry.member.mp valid.record
  have hit := List.mem_map_of_mem (f := row) (List.mem_filter.mpr ⟨mem,helper⟩)
  rw [catalog.1] at hit
  obtain ⟨k,_,same⟩ := List.mem_map.mp hit
  refine ⟨k,same.symm,?_⟩
  have name : e.image.file.owner = owner k :=
    own.symm.trans (congrArg (fun z => z.2.1) same.symm)
  unfold Image
  unfold owner at name
  cases ck : common k with
  | some j =>
    rw [ck] at name
    exact ok.guarded.all j e.image valid.file name
  | none =>
    rw [ck] at name
    have mem' := CodeC10Moves.classified k
    simp [ck] at mem'
    exact ok.special.all k mem' e.image valid.file name

theorem agrees (ok : Bundle files) (h : Host) (c : Call n) (pos : 0 < c.quantity) :
    dispatch files h c = some [recorded c] ↔ Compatible h c := by
  rw [CodeC10Moves.dispatched ok]
  have iff : CodeMoveDecode.proposal h c = some [recorded c] ↔
      outcome h c = .send ∧ op h c = recorded c := by
    unfold CodeMoveDecode.proposal
    cases outcome h c <;> simp
  rw [iff,send_iff]
  cases k : c.kind <;> simp [op,selected,amount,recorded,Compatible,k,pos]
  case margin => cases h.market c.market <;> simp [and_assoc]
  case perps => cases h.convert c.whole <;> simp [and_assoc]

theorem recovered {src dst : Fin n} {a q : Nat}
    (w : Witness env t i card site b ⟨a,.transfer src dst q⟩)
    (mem : card ∈ CodeC10Catalog.book) (live : i < (env.model.word t).length)
    (k : Kind) (market : String) (z : Int) (f : SourceScope.Defaults n) :
    recover (CodeScoped.isolate env t f) t i b k market z =
      some ⟨k,src,dst,a,q,market,z⟩ := by
  have atSlot := fun slot value used =>
    (CodeC10Receipt.argument (slot := slot) (v := value) w mem live used "" id)
  obtain ⟨_,_,_,a1⟩ := atSlot "source" (.account src) (by simp [fields])
  obtain ⟨_,_,_,a2⟩ := atSlot "destination" (.account dst) (by simp [fields])
  obtain ⟨_,_,_,a3⟩ := atSlot "asset_definition" (.asset a) (by simp [fields])
  obtain ⟨_,_,_,a4⟩ := atSlot "amount" (.quantity q) (by simp [fields])
  rw [recover,a1 f,a2 f,a3 f,a4 f]
  rfl

structure Replay (files : List Loaded) (env : SourceBatch.Inputs n) (t : AssetIntent.Ticket)
    (i : Nat) (b : AssetBinding.Binding) (o : Op n) (auth : Admit n)
    (s u : State n) (k : Kind) : Prop where
  cases : ∀ market z, ∃ c, (∀ f, recover (CodeScoped.isolate env t f) t i b k market z = some c) ∧
    c.kind = k ∧ c.market = market ∧ c.whole = z ∧ recorded c = o ∧ 0 < c.quantity ∧
    ∀ h, (dispatch files h c = some [o] ↔ Compatible h c) ∧
      (Compatible h c → run files auth h s [c] = some u)

theorem replay (ok : Bundle files) (valid : Valid files e)
    (w : Witness env t i e.card site b o) (live : i < (env.model.word t).length)
    (paid : Ledger.step auth s o = some u) (helper : CodeC10Helper.helper e.card = true) :
    ∃ k, row e.card = key k ∧ Image e.image k ∧ Replay files env t i b o auth s u k := by
  obtain ⟨k,atSite,image⟩ := select ok valid helper
  refine ⟨k,atSite,image,⟨fun market z => ?_⟩⟩
  have kind : AssetTrace.kind o.action = .transfer :=
    w.ledger.symm.trans (congrArg (fun r => r.2.2.2.2.1) atSite)
  obtain ⟨a,act⟩ := o
  cases act <;> try contradiction
  case transfer src dst q =>
    let c : Call n := ⟨k,src,dst,a,q,market,z⟩
    have pos : 0 < q := by
      have allow := paid
      simp [Ledger.step,Ledger.allowed] at allow
      exact allow.1.2.2.1
    refine ⟨c,recovered w (CodeC10Entry.member.mp valid.record).1 live k market z,
      rfl,rfl,rfl,rfl,pos,fun h => ?_⟩
    have eq := agrees ok h c pos
    refine ⟨eq,fun yes => ?_⟩
    rw [run,CodeC10Moves.collect,eq.mpr yes]
    exact show (Ledger.step auth s ⟨a,.transfer src dst q⟩).bind some = some u by rw [paid]; rfl

end SoraSwap.CodeC10MoveJournal
