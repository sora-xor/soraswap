/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ReservePacket

/-!
Construct the two required storage values from the exact public
transfer frames. The request supplies the namespace and the receipt
supplies the identity readers. Neither the opening paths, stored bytes
nor a write prefix are selected independently by the prover.
-/
namespace SoraSwap.CodeC10ReserveStore
open CodeC10ReservePacket (Packet)
open CodeC10PrincipalValue (Context)
open CodeMoveStorage (Snapshot)
open CodeMoveSpec (Call)
open AssetIntent (Ticket)
open StatePoint (Proof Store commitment)
open StateRoot (Bytes Word)
open StateJournal (Event)
open StateCell (Codec base)
open StateRecord (Shape)
open CodeC10Policy (Loaded)
open Ledger (State Admit)

variable {n : Nat} {files : List Loaded} {c : Context n} {t : Ticket} {p : Packet}
  {u v : State n} {auth : Admit n} {src dst : Fin n} {a q : Nat} {db : Store}
  {root : Word} {ps : List Proof}

def codec (c : Context n) : Codec := ⟨c.profile,c.chain⟩

def accountPath (t : Ticket) := base t.address "CoverAccount"
def assetPath (t : Ticket) := base t.address "CoverSettlementAsset"
def accountValue (p : Packet) := StateRecord.pack (Shape.scalar .account).digest [p.destination]
def assetValue (p : Packet) := StateRecord.pack (Shape.scalar .asset).digest [p.asset]

def journal (t : Ticket) (p : Packet) : List Event :=
  [.get (accountPath t) (some (accountValue p)),.get (assetPath t) (some (assetValue p)),.payment]

def accountSlot : StateCell.Slot := ⟨⟨"CoverAccount",none,.scalar .account⟩,0,"",.account⟩
def assetSlot : StateCell.Slot := ⟨⟨"CoverSettlementAsset",none,.scalar .asset⟩,0,"",.asset⟩

theorem slots :
    StateCell.select "cover.policy_manager" "CoverAccount" none = some accountSlot ∧
    StateCell.select "cover.policy_manager" "CoverSettlementAsset" none = some assetSlot := by
  decide +kernel

def identities (c : Context n) (p : Packet) : Option (Fin n × Ledger.Asset) := do
  let some (.account target) ← StateCell.decode (codec c) accountSlot (some (accountValue p)) | none
  let some (.asset coin) ← StateCell.decode (codec c) assetSlot (some (assetValue p)) | none
  return (← c.account target,← c.asset coin)

def check (c : Context n) (t : Ticket) (p : Packet) (dst : Fin n) (a : Nat)
    (root : Word) (ps : List Proof) :=
  decide (t.contract = "cover.policy_manager" ∧ t.method = "fund_reserve" ∧
    identities c p = some (dst,a)) && StateJournal.accepts root ps (journal t p)

def snapshot (c : Context n) (t : Ticket) (db : Store) : Snapshot :=
  ⟨codec c,fun _ => t.address,StatePoint.read db,c.asset,CodeMoveConversion.convert⟩

def call (src dst : Fin n) (a q : Nat) : Call n := ⟨.cover,src,dst,a,q,"",0⟩

structure Bound (c : Context n) (t : Ticket) (p : Packet) (dst : Fin n) (a : Nat)
    (db : Store) (ps : List Proof) : Prop where
  contract : t.contract = "cover.policy_manager"
  method : t.method = "fund_reserve"
  valid : StateJournal.Valid (StatePoint.read db) (journal t p)
  distinct : (ps.map Proof.path).Nodup
  minimal : ∀ k, k ∈ ps.map Proof.path ↔ k ∈ StateJournal.needed (journal t p)
  recipient : StatePoint.read db (accountPath t) = some (accountValue p)
  settlement : StatePoint.read db (assetPath t) = some (assetValue p)
  typed : ∃ target coin,
    StateCell.decode (codec c) accountSlot (StatePoint.read db (accountPath t)) =
      some (some (.account target)) ∧ c.account target = some dst ∧
    StateCell.decode (codec c) assetSlot (StatePoint.read db (assetPath t)) =
      some (some (.asset coin)) ∧ c.asset coin = some a
  read : CodeMoveStorage.read (snapshot c t db) .cover "" = some a

theorem selected (yes : identities c p = some (dst,a)) :
    ∃ target coin,
      StateCell.decode (codec c) accountSlot (some (accountValue p)) = some (some (.account target)) ∧
      c.account target = some dst ∧
      StateCell.decode (codec c) assetSlot (some (assetValue p)) = some (some (.asset coin)) ∧
      c.asset coin = some a := by
  unfold identities at yes
  generalize StateCell.decode (codec c) accountSlot (some (accountValue p)) = l at *
  generalize StateCell.decode (codec c) assetSlot (some (assetValue p)) = r at *
  simp only [bind,Option.bind_eq_some_iff] at yes
  obtain ⟨v,got,rest⟩ := yes
  cases v with
  | none => contradiction
  | some v =>
    cases v <;> try contradiction
    case account target =>
      simp only [Option.bind_eq_some_iff] at rest
      obtain ⟨w,loaded,more⟩ := rest
      cases w with
      | none => contradiction
      | some w =>
        cases w <;> try contradiction
        case asset coin =>
          simp only [Option.bind_eq_some_iff] at more
          obtain ⟨i,person,x,id,eq⟩ := more
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
          exact ⟨target,coin,got,person,loaded,id⟩

theorem bound (fits : StatePoint.size db < 2^64) (safe : ¬ StateJournal.ConflictAt db ps)
    (pass : check c t p dst a (commitment db) ps = true) : Bound c t p dst a db ps := by
  obtain ⟨typed,ok⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨owner,method,ids⟩ := of_decide_eq_true typed
  obtain ⟨valid,distinct,minimal⟩ := StateJournal.sound fits ok safe
  have target : StatePoint.read db (accountPath t) = some (accountValue p) :=
    valid [] (.get (accountPath t) (some (accountValue p)))
      [.get (assetPath t) (some (assetValue p)),.payment] rfl
  have asset : StatePoint.read db (assetPath t) = some (assetValue p) :=
    valid [.get (accountPath t) (some (accountValue p))]
      (.get (assetPath t) (some (assetValue p))) [.payment] rfl
  refine ⟨owner,method,valid,distinct,minimal,target,asset,?_,?_⟩
  · rw [target,asset]; exact selected ids
  · obtain ⟨_,coin,_,_,data,hit⟩ := selected ids
    have loc : CodeMoveStorage.location (snapshot c t db) .cover "" = some (assetPath t) := rfl
    have slot : StateCell.select (CodeMoveBlocks.site CodeMoveStorage.Field.cover.kind).owner
        CodeMoveStorage.Field.cover.label (CodeMoveStorage.Field.cover.key "") = some assetSlot := slots.2
    rw [CodeMoveStorage.read,slot]
    simp only [bind,Option.bind_some,loc]
    simp only [snapshot,asset,data,Option.bind_some]
    exact hit

theorem supported (seen : Bound c t p dst a db ps) (positive : 0 < q) (ne : src ≠ dst)
    (images : CodeC10Moves.Bundle files) :
    CodeC10MoveOpening.verify files (snapshot c t db) (call src dst a q) = true :=
  (CodeC10MoveOpening.exact_check images).mpr ⟨positive,ne,seen.read⟩

theorem replay (seen : Bound c t p dst a db ps) (positive : 0 < q) (ne : src ≠ dst)
    (images : CodeC10Moves.Bundle files)
    (paid : Ledger.step auth u ⟨a,.transfer src dst q⟩ = some v) :
    let h := CodeMoveStorage.host (snapshot c t db)
    CodeC10Moves.dispatch files h (call src dst a q) = some [⟨a,.transfer src dst q⟩] ∧
    CodeC10Moves.run files auth h u [call src dst a q] = some v := by
  have verified := supported seen positive ne images
  have yes : CodeC10Moves.dispatch files (CodeMoveStorage.host (snapshot c t db))
      (call src dst a q) = some [⟨a,.transfer src dst q⟩] :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp verified).2
  exact ⟨yes,by simp [CodeC10Moves.run,CodeC10Moves.collect,yes,Ledger.run,paid]⟩

theorem deterministic {other : Store} {points : List Proof}
    (left : Bound c t p dst a db ps) (right : Bound c t p dst a other points)
    (images : CodeC10Moves.Bundle files) (src : Fin n) (q : Nat) :
    let x := call src dst a q
    let h := fun store => CodeMoveStorage.host (snapshot c t store)
    CodeC10MovePrivacy.observe files (h db) x = CodeC10MovePrivacy.observe files (h other) x ∧
    CodeC10Moves.dispatch files (h db) x = CodeC10Moves.dispatch files (h other) x := by
  apply CodeC10MoveOpening.private_records (s := snapshot c t db) (t := snapshot c t other) images
  exact left.read.trans right.read.symm

end SoraSwap.CodeC10ReserveStore
