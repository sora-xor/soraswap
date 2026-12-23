/- SPDX-License-Identifier: Apache-2.0 -/
import C10WireAdmission

namespace WireCertificate
open SoraSwap
open NativeC10WriterHistory (Linked)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding owner)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged)
open MultiSigner (Step events ledger)
open PostedHistory (Batch)
open CodeC10Privacy (Packet Channel)
open SignerTimeline (Population Event)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open Iroha (LedgerEvent AssetKey)
open Native (debit)
open NativeC10HistoryApproval (Signer)
open WriterCredentials (outputs Protected)
open WireList (Capture capture)
open Ledger (Op)
open WireLocation (index)
open WireNetwork (taira)
open ClientIdentity (Present Request)
open WirePrivacy (joined)
open WireTrace (browser)
open WireOperations (state Posted)
open WireAdmission (Admitted)
open CanonicalRequest (Accepted)
open WireHistory (Matched)
set_option Elab.async false

variable {n : Nat} {enc : Encoding} {layout : Layout n} {protect : Users} {strict : Bool}
  {p : Population} {w endStore : Store} {steps : List (Step p n)} {ts : List Tagged}
  {bs : List (Batch n)} {ps : List Packet} {rows : List Row} {forms : Codecs}
  {secrets : Credentials} {raw : Bytes} {idle : List Nat} {texts : List String}
  {order : List (Option Channel)} {s : Ledger.State n} {key : AssetKey} {e : LedgerEvent}
  {left right : List Tagged} {vs : List Capture} {k i : Nat} {b : Batch n} {op : Op n}
  {env : Present} {client : Request} {l z : Iroha.Ledger}

/-- Evidence at one signed operation. A call can contain multiple
operations and each operation has an independently identified state. -/
structure Bound (enc : Encoding) (layout : Layout n) (protect : Users)
    (p : Population) (s : Ledger.State n) (steps : List (Step p n)) (bs : List (Batch n))
    (ps : List Packet) (forms : Codecs) (secrets : Credentials)
    (raw : Bytes) (order : List (Option Channel)) (vs : List Capture)
    (k i : Nat) (b : Batch n) (op : Op n) (l : Iroha.Ledger)
    (cap : Capture) (j : Nat) (req : Accepted) : Prop where
  receipt : vs[k]? = some cap
  matched : Matched enc 369 taira p steps b j req cap
  logged : ∃ d, Event.send j (.browser d) ∈ events steps ∧ capture d = cap
  signer : Signer 369 p s steps ps forms secrets b j req
  admitted : Admitted s steps bs k i b op j req
  payer : ∀ key : AssetKey, 0 < debit l key (layout.event op) → protect key.account = true →
    key.account = owner enc (p.verification j)
  privateOutputs : ∀ out ∈ joined (browser (events steps)) raw ps order ::
    joined vs raw ps order :: outputs raw ps order,
    Protected p j out ∧ SeedIntervals.Safe (p.secret j) out

variable (history : Linked compiled registryCodes bundle targetCalls signingBytes enc 369
    layout protect strict taira.bytes p s w endStore steps ts bs ps rows)
    (ok : WireTaira.release env client enc protect s steps forms secrets idle texts ps rows order bs vs = some raw)

include history ok in
theorem bound (record : Posted layout s (ledger s steps) w endStore ts bs k i b op left right l z) :
    ∃ cap j req, Bound enc layout protect p s steps bs ps forms secrets raw order vs k i b op l cap j req := by
  obtain ⟨old,_,verified,_,original,pass⟩ := WireTaira.accepted.mp ok
  have mem := List.mem_of_getElem? record.batch
  have inside := List.mem_of_getElem? record.operation
  have span := (NativeC10WriterHistory.paired history).1
  have path := NativeC10Series.replayed (NativeC10History.series span)
  obtain ⟨j,r,bill,payer⟩ := path.witness b mem
  obtain ⟨cap,slot,valid⟩ := WireList.atIndex verified record.batch
  have review := (WriterCredentials.accepted.mp (WalletScreen.accepted.mp old).1).2.1
  have signer := NativeC10HistoryApproval.signer span review mem bill.tag
  have actual := WireAdmission.admitted path.order (WireOrder.checked history old)
    record.batch record.operation signer
  refine ⟨cap,j,r,slot,WireHistory.sound history mem bill valid,WireTaira.provenance ok record.batch
    slot bill.tag,signer,actual,?_,?_⟩
  · intro key cost guarded
    have kind := path.accounting.kind (layout.event op)
      (List.mem_of_getElem? (WireLocation.selectedAt record.physical))
    rw [NativePosting.charge _ _ _ kind] at cost
    exact payer op inside key cost guarded
  · intro out mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact (WirePrivacy.guarded history old original).profiles j (.inl signer.used)
    rcases List.mem_cons.mp mem with rfl|mem
    · exact (WirePrivacy.guarded history old pass).profiles j (.inl signer.used)
    exact (WalletScreen.guarded history old mem).profiles j (.inl signer.used)

/- Every committed operation, in original call and operation order. -/
include history ok in
theorem atOperation (slot : bs[k]? = some b) (atOp : b.ops[i]? = some op) :
    ∃ left right l z cap j req,
      Posted layout s (ledger s steps) w endStore ts bs k i b op left right l z ∧
      Bound enc layout protect p s steps bs ps forms secrets raw order vs k i b op l cap j req := by
  have span := (NativeC10WriterHistory.paired history).1
  have path := NativeC10Series.replayed (NativeC10History.series span)
  obtain ⟨left,right,split,count⟩ := WireLocation.toEvent path.ordered slot atOp
  obtain ⟨l,z,record⟩ := WireOperations.posted history slot atOp split count
  obtain ⟨cap,j,r,proof⟩ := bound history ok record
  exact ⟨left,right,l,z,cap,j,r,record,proof⟩

/- Conversely, no principal event can be inserted between signed operations.
Auxiliary events stay in both physical cuts and consume no principal index. -/
include history ok in
theorem atEvent (split : ts = left ++ (true,e) :: right) :
    ∃ k i b op l z cap j req, layout.event op = e ∧
      Posted layout s (ledger s steps) w endStore ts bs k i b op left right l z ∧
      Bound enc layout protect p s steps bs ps forms secrets raw order vs k i b op l cap j req := by
  have span := (NativeC10WriterHistory.paired history).1
  have path := NativeC10Series.replayed (NativeC10History.series span)
  obtain ⟨k,i,b,op,slot,atOp,count,rfl⟩ := WireLocation.fromEvent path.ordered split
  obtain ⟨l,z,record⟩ := WireOperations.posted history slot atOp split count.symm
  obtain ⟨cap,j,r,proof⟩ := bound history ok record
  exact ⟨k,i,b,op,l,z,cap,j,r,rfl,record,proof⟩

open Lean in
run_elab do
  for name in #[`WireCertificate.bound,
      `WireCertificate.atOperation,
      `WireCertificate.atEvent] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WireCertificate
