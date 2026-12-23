/- SPDX-License-Identifier: Apache-2.0 -/
import C10WalletDisclosure
import SoraSwap.WireOrigin

namespace WireRecords
open SoraSwap
open NativeC10WriterHistory (Linked)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding owner)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged)
open MultiSigner (Step events)
open PostedHistory (Batch batch)
open CodeC10Privacy (Packet)
open CodeC10Policy (Loaded)
open SignerTimeline (Population Event)
open SigningFiles (Bytes)
open CanonicalRequest (Accepted)
open NativeC10Registered (Deployed)
open Authority.Projection (authority)
open RequestSigning.Projection (Network)
set_option Elab.async false

variable {n : Nat} {files : List Loaded} {codes : List Nat}
  {entries : List AssetAccess.Entry} {table : CodeC10Dispatch.Table} {messages : List Bytes}
  {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {strict : Bool}
  {network : Bytes} {p : Population} {s : Ledger.State n} {w v : Store}
  {steps : List (Step p n)} {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet}
  {rows : List Row} {b : Batch n} {j : Nat} {req : Accepted} {net : Network}

/-- Tie the actual registry root and method to the body of this
posted request. The account discriminant and network are independent. -/
structure Entry (enc : Encoding) (chain : UInt16) (network : Bytes) (p : Population)
    (b : Batch n) (j : Nat) (req : Accepted) : Prop where
  tag : b.tag = some (j,req.val)
  codec : p.fields j = BodyCodec.decode
  networkBytes : req.val.network = network
  method : req.val.method = Submission.post
  path : req.val.path = Submission.callPath
  query : req.val.pairs = []
  account : BodyCodec.decode req.val.body "authority" = some (authority chain (p.verification j))
  noAlias : BodyCodec.decode req.val.body "contract_alias" = none
  target : ∃ (ctx : NativeC10Registry.Context) (i : NativeC10Authority.Invocation) (contract : String),
    ctx.network = network ∧ Deployed ctx req i.root.address ∧
    i.caller = owner enc (p.verification j) ∧
    BodyCodec.decode req.val.body "contract_address" = some i.root.address ∧
    BodyCodec.decode req.val.body "entrypoint" = some i.root.entry ∧
    b.name = contract ++ "." ++ i.root.entry

theorem fromRecord {ctx hist states i limit d r xs tr captures names lit cs rs log call a}
    (record : NativeC10Package.Record files codes entries table messages ctx hist states i enc chain
      m protect limit strict d w v r xs tr captures names lit cs rs log call a req)
    (net : r.d.network = network) : Entry enc chain network r.p (batch call) a.ticket.key req := by
  have one := record.receipt.browser
  have valid := record.receipt.network
  obtain ⟨_,_,_,root,issued⟩ := PostedHistory.lookup_iff.mp one.approved
  have request := one.request
  obtain ⟨head,tail,first⟩ := List.exists_cons_of_ne_nil
    (show MultiSigner.journal r.s r.xs ≠ [] by
      intro empty
      exact one.nonempty (by simp [CodeC10Exposure.ops,empty]))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,bound,_⟩ := one.each [] head tail first
  have addr := issued.valid.address
  have entry := issued.valid.entry
  rw [AssetIntent.Ticket.fields,request,← bound.address] at addr
  rw [AssetIntent.Ticket.fields,request,← bound.entry] at entry
  refine ⟨by simp [batch,one.identified],record.checked.audit.codec _,valid.signed.trans net,
    by rw [← request]; exact issued.valid.method,
    by rw [← request]; exact issued.valid.path,
    by rw [← request]; exact issued.valid.query,bound.authority,bound.noAlias,
    _,i,a.ticket.contract,valid.registry.symm.trans (valid.signed.trans net),valid.root,
    bound.caller,addr,entry,?_⟩
  rw [← root,issued.valid.name,AssetIntent.Ticket.root,bound.entry]

theorem every (history : Linked files codes entries table messages enc chain m protect strict network p
    s w v steps ts bs ps rows) :
    ∀ b ∈ bs, ∃ j req, Entry enc chain network p b j req := by
  induction history with
  | nil => simp
  | cons record net release hub rest ih =>
    intro b hit
    rcases List.mem_cons.mp hit with rfl|later
    · exact ⟨_,_,fromRecord record net⟩
    · exact ih b later

theorem entry (history : Linked files codes entries table messages enc chain m protect strict network p
    s w v steps ts bs ps rows) (mem : b ∈ bs) (tag : b.tag = some (j,req.val)) :
    Entry enc chain network p b j req := by
  obtain ⟨k,q,original⟩ := every history _ mem
  obtain ⟨a,e⟩ := Prod.mk.inj (Option.some.inj (original.tag.symm.trans tag))
  cases a
  cases Subtype.ext e
  exact original

theorem sent (h : Entry enc chain net.bytes p b j req)
    (payer : NativeC10Batch.Paid chain p steps b j req) :
    ∃ d sig, Event.send j (.browser d) ∈ events steps ∧ WireOrigin.Sent chain net p j req d sig := by
  obtain ⟨d,sig,mem,same,bound,pair⟩ := payer.evidence
  exact ⟨d,sig,mem,WireOrigin.observed h.codec h.networkBytes h.account same bound pair⟩

open Lean in
run_elab do
  for name in #[`WireRecords.fromRecord,
      `WireRecords.every,
      `WireRecords.entry,
      `WireRecords.sent] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WireRecords
