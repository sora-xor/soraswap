/- SPDX-License-Identifier: Apache-2.0 -/
import C10WireRecords
import SoraSwap.WireList

namespace WireHistory
open SoraSwap
open NativeC10WriterHistory (Linked)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding owner)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged)
open MultiSigner (Step events)
open PostedHistory (Batch)
open CodeC10Privacy (Packet)
open CodeC10Policy (Loaded)
open SignerTimeline (Population Event)
open SigningFiles (Bytes)
open CanonicalRequest (Accepted)
open NativeC10Registered (Deployed)
open Authority.Projection (authority)
open RequestSigning.Projection (Network)
open WireList (Capture capture item verify project)
open WireCheck (view)
open AccountHeader (identifier)
open NativeC10Batch (Paid)
set_option Elab.async false

variable {n : Nat} {files : List Loaded} {codes : List Nat}
  {entries : List AssetAccess.Entry} {table : CodeC10Dispatch.Table} {messages : List Bytes}
  {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {strict : Bool}
  {network : Bytes} {p : Population} {s : Ledger.State n} {w v : Store}
  {steps : List (Step p n)} {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet}
  {rows : List Row} {b : Batch n} {j : Nat} {req : Accepted} {net : Network} {cap : Capture}
  {vs : List Capture} {k : Nat}

def Original (enc : Encoding) (chain : UInt16) (net : Network) (p : Population)
    (steps : List (Step p n)) (b : Batch n) (cap : Capture) :=
  ∃ j req d sig, WireRecords.Entry enc chain net.bytes p b j req ∧
    Event.send j (.browser d) ∈ events steps ∧ WireOrigin.Sent chain net p j req d sig ∧
    cap = capture d

variable (history : Linked files codes entries table messages enc chain m protect strict net.bytes p
    s w v steps ts bs ps rows)

include history in
theorem observed (mem : b ∈ bs) :
    ∃ cap, Original enc chain net p steps b cap ∧ item chain net (project p) b cap = true := by
  have span := (NativeC10WriterHistory.paired history).1
  have path := NativeC10Series.replayed (NativeC10History.series span)
  obtain ⟨j,r,payer,_⟩ := path.witness b mem
  have record := WireRecords.entry history mem payer.tag
  obtain ⟨d,sig,seen,bound⟩ := WireRecords.sent (net := net) record payer
  exact ⟨capture d,⟨j,r,d,sig,record,seen,bound,rfl⟩,(WireList.tagged payer.tag).mpr
    ⟨congrArg CanonicalRequest.Request.body bound.request,WireMatch.publicCheck bound record.codec record.noAlias⟩⟩

private theorem collect (all : ∀ b ∈ bs, ∃ cap, Original enc chain net p steps b cap ∧
    item chain net (project p) b cap = true) :
    ∃ vs, verify chain net (project p) bs vs = true ∧
      ∀ k : Nat, ∀ b, bs[k]? = some b → ∃ cap, vs[k]? = some cap ∧ Original enc chain net p steps b cap := by
  induction bs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a bs ih =>
    obtain ⟨cap,actual,ok⟩ := all a List.mem_cons_self
    obtain ⟨tail,checked,each⟩ := ih fun b h => all b (List.mem_cons_of_mem a h)
    refine ⟨cap :: tail,Bool.and_eq_true_iff.mpr ⟨ok,checked⟩,?_⟩
    intro k b pos
    cases k with
    | zero =>
      cases Option.some.inj pos
      exact ⟨cap,rfl,actual⟩
    | succ k => exact each k b pos

include history in
theorem complete :
    ∃ vs, verify chain net (project p) bs vs = true ∧
      ∀ k : Nat, ∀ b, bs[k]? = some b → ∃ cap, vs[k]? = some cap ∧ Original enc chain net p steps b cap := by
  exact collect fun _ h => observed history h

structure Matched (enc : Encoding) (chain : UInt16) (net : Network) (p : Population)
    (steps : List (Step p n)) (b : Batch n) (j : Nat) (req : Accepted) (cap : Capture) : Prop where
  record : WireRecords.Entry enc chain net.bytes p b j req
  payer : Paid chain p steps b j req
  body : req.val.body = cap.body
  network : cap.frame.network = RequestSigning.identifier net
  selected : cap.frame.account = authority chain (p.verification j)
  identified : ∀ other id, I105Readings.Projection.decode other cap.frame.account = some id ↔
    other = chain ∧ id = identifier (p.verification j).val
  key : SignatureEncoding.decode cap.frame.headers.publicKey = some (p.verification j).val
  target : ∃ (ctx : NativeC10Registry.Context) (i : NativeC10Authority.Invocation) (contract : String),
    ctx.network = net.bytes ∧ Deployed ctx req cap.frame.address ∧
    i.caller = owner enc (p.verification j) ∧
    i.root.address = cap.frame.address ∧ i.root.entry = cap.frame.entry ∧
    b.name = contract ++ "." ++ cap.frame.entry
  checked : EdDelivery.Correct
    (WireCheck.input p.blake (p.sha j) (p.verification j) req.val cap.frame)
  event : ∃ d sig, Event.send j (.browser d) ∈ events steps ∧ WireOrigin.Sent chain net p j req d sig ∧
    WireMatch.Same (view d) cap.frame

include history in
theorem sound (mem : b ∈ bs) (payer : Paid chain p steps b j req)
    (ok : item chain net (project p) b cap = true) :
    Matched enc chain net p steps b j req cap := by
  have record := WireRecords.entry history mem payer.tag
  obtain ⟨d,sig,seen,bound⟩ := WireRecords.sent (net := net) record payer
  obtain ⟨body,valid⟩ := (WireList.tagged payer.tag).mp ok
  have equal := ((WireMatch.exact (WireMatch.publicCheck bound record.codec record.noAlias)).mp valid).1
  obtain ⟨network,account,_,_,_,key,_⟩ := (show WireMatch.Same (view d) cap.frame from equal)
  obtain ⟨_,_,route,proof⟩ := WireCheck.accepted.mp valid
  obtain ⟨_,_,_,dest,_,method,_⟩ := of_decide_eq_true route
  refine ⟨record,payer,body,network.symm.trans bound.selected,account.symm.trans bound.principal,
    ?_,?_,?_,proof,d,sig,seen,bound,equal⟩
  · rw [← account]
    exact WireOrigin.identified bound
  · rw [← key]
    exact bound.rawKey
  · obtain ⟨ctx,i,contract,nw,deployed,caller,addr,entry,name⟩ := record.target
    have a := Option.some.inj (addr.symm.trans dest)
    have e := Option.some.inj (entry.symm.trans method)
    exact ⟨ctx,i,contract,nw,a ▸ deployed,caller,a,e,e ▸ name⟩

include history in
theorem each (ok : verify chain net (project p) bs vs = true) (pos : bs[k]? = some b) :
    ∃ cap j req, vs[k]? = some cap ∧ Matched enc chain net p steps b j req cap := by
  obtain ⟨cap,slot,valid⟩ := WireList.atIndex ok pos
  have mem := List.mem_of_getElem? pos
  have path := NativeC10Series.replayed (NativeC10History.series (NativeC10WriterHistory.paired history).1)
  obtain ⟨j,r,payer,_⟩ := path.witness b mem
  exact ⟨cap,j,r,slot,sound history mem payer valid⟩

open Lean in
run_elab do
  for name in #[`WireHistory.observed,
      `WireHistory.complete,
      `WireHistory.sound,
      `WireHistory.each] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WireHistory
