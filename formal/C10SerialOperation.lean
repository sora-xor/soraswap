/- SPDX-License-Identifier: Apache-2.0 -/
import C10SerialTrace

namespace SerialOperation
open SoraSwap
open MultiSigner (Step events ledger)
open SignerTimeline (Population Event)
open TransactionJournal (Checkpoint advance)
open TransactionOnce (stamp reserve)
open PostedHistory (Batch posted)
open WireList (Capture)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open CodeC10Privacy (Packet Channel)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open WireNetwork (taira)
set_option Elab.async false
open SerialGate (Entry Policy commit inspect)
open SerialRun (steps receipts run)
open SerialRelease (merge release)
open NativeOwnerRules (owner)
open NativeC10WriterHistory (Linked)
open NativeProgram (Store)
open NativePosting (Tagged)
open NativeScale (Layout)
open AttemptRollback (trim)
open WireCertificate (Bound)
open WireOperations (Posted)
open AttemptOperation (Witness)
open SerialTrace (Consecutive)
open SignatureEncoding (encode)
open DetachedSigning.Projection (digest)
open CanonicalRequest (Accepted)

variable {n : Nat} {p : Population} {cfg : Policy} {a b : Entry p n}
  {start mid last : Checkpoint n} {raw out : Bytes} {v u : Capture}
  {pages front rest : List (Entry p n)} {ys xs zs : List Bytes}
  {order : List (Option Channel)}
  {cfgStrict : Bool} {m : Layout n} {w z h : Store} {s : Ledger.State n}
  {ts us : List Tagged} {bs cs : List (Batch n)}
  {k i j l : Nat} {req : Accepted} {batch : Batch n} {op : Ledger.Op n}
  {e : Iroha.LedgerEvent} {pre post : List Tagged} {left right : Iroha.Ledger}

structure Reserved (start last : Checkpoint n) (p : Population) (pages : List (Entry p n))
    (k j : Nat) (v : Capture) : Prop where
  receipt : (receipts pages)[k]? = some v
  signed : stamp PayloadHash.digest v =
    (encode (p.verification j).val,digest p.blake v.frame.payload)
  unused : stamp PayloadHash.digest v ∉ start.used
  position : last.used[start.used.length + k]? = some (stamp PayloadHash.digest v)
  exclusive : ∀ i, last.used[i]? = some (stamp PayloadHash.digest v) → i = start.used.length + k

theorem reserved (ok : release cfg start pages order = some (last,raw))
    (slot : (posted start.balances (steps pages))[k]? = some batch)
    (tag : batch.tag = some (j,req.val)) (pos : (receipts pages)[k]? = some v) :
    Reserved start last p pages k j v := by
  have path := SerialRelease.journal ok
  have atIndex := TransactionPosition.index path pos
  have unique := (TransactionJournal.consumed path).2
  refine ⟨pos,TransactionPosition.exactKey path slot tag pos,
    (TransactionJournal.fresh path (List.mem_of_getElem? pos)).1,atIndex,?_⟩
  intro i hit
  exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hit).choose unique).mp
    (hit.trans atIndex.symm)

theorem atOperation
    (trace : Consecutive cfg m cfgStrict p start.balances w z pages ts bs)
    (ok : release cfg start pages order = some (last,raw))
    (slot : bs[k]? = some batch) (hit : batch.ops[i]? = some op) :
    ∃ pre post left right cap j req,
      Posted m start.balances last.balances w z ts bs k i batch op pre post left right ∧
      Bound cfg.enc m cfg.protect p start.balances (steps pages) bs (pages.flatMap Entry.packets)
        cfg.forms cfg.secrets raw order (receipts pages) k i batch op left cap j req ∧
      Witness start.balances (steps pages) bs k i batch op cap j req ∧
      Reserved start last p pages k j cap := by
  obtain ⟨pre,post,left,right,cap,j,req,record,signed,call⟩ :=
    AttemptOperation.atOperation (SerialTrace.linked trace)
      (SerialRelease.accepted.mp ok).2 slot hit
  rw [(SerialRelease.sameLedger ok).1]
  refine ⟨_,_,_,_,_,_,_,record,signed,call,?_⟩
  rw [← SerialTrace.orderEq trace] at slot
  exact reserved ok slot signed.signer.paid.tag signed.receipt

theorem atEvent
    (trace : Consecutive cfg m cfgStrict p start.balances w z pages ts bs)
    (ok : release cfg start pages order = some (last,raw))
    (physical : ts = pre ++ (true,e) :: post) :
    ∃ k i batch op left right cap j req, m.event op = e ∧
      Posted m start.balances last.balances w z ts bs k i batch op pre post left right ∧
      Bound cfg.enc m cfg.protect p start.balances (steps pages) bs (pages.flatMap Entry.packets)
        cfg.forms cfg.secrets raw order (receipts pages) k i batch op left cap j req ∧
      Witness start.balances (steps pages) bs k i batch op cap j req ∧
      Reserved start last p pages k j cap := by
  obtain ⟨k,i,batch,op,left,right,cap,j,req,eq,record,signed,call⟩ :=
    AttemptOperation.atEvent (SerialTrace.linked trace) (SerialRelease.accepted.mp ok).2 physical
  rw [(SerialRelease.sameLedger ok).1]
  refine ⟨_,_,_,_,_,_,_,_,_,eq,record,signed,call,?_⟩
  have slot := record.batch
  rw [← SerialTrace.orderEq trace] at slot
  exact reserved ok slot signed.signer.paid.tag signed.receipt

open Lean in
run_elab do
  for name in #[`SerialOperation.reserved,
      `SerialOperation.atOperation,
      `SerialOperation.atEvent] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end SerialOperation
