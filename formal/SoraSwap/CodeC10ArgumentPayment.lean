/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ArgumentSelection

/-! Reissue the approval from the arguments read out of the very first
guest state, with the same directory, actor and asset resolution. -/
namespace SoraSwap.CodeC10ArgumentPayment
open CodeC10ArgumentBrowser (Seed Bound)
open CodeC10Guest (execute current)
open CodeC10GuestCalls (Invocation)
open CodeC10Exposure (Run)
open CodeC10HostFrame (Word)
open IdSyntax (Profile)
open AssetPermit (Approval)
open CanonicalRequest (Accepted)
open AssetSignatures (all)
open BrowserSubmission (Delivery)
open MultiSigner (Call events)
open PostedHistory (posted batch Approved)
open SignerTimeline (Event)
open CodeC10ArgumentSelection (start select)
open CodeC10ArgumentRecord (restore)

variable {n : Nat}

def values (p : Profile) (chain : UInt16) (j : Invocation) (a : Approval n) := do
  let s ← execute j.ctx j.root j.regs j.mem 0
  restore p chain a.ticket.signature.params (current s) s.space.mem

def reissue (p : Profile) (chain : UInt16) (j : Invocation) (r : Run n Word) (a : Approval n) := do
  let vs ← values p chain j a
  a.lines.mapM (AssetInstruction.issue r.d.resolve (r.d.users a.ticket.key).account vs)

structure Paid (p : Profile) (chain : UInt16) (e : Seed) (j : Invocation)
    (r : Run n Word) (call : Call n) (a : Approval n) (req : Accepted)
    (delivery : Delivery (r.p.context a.ticket.key)) : Prop where
  ticket : WriterBody.restore r.d.users a.ticket.key req.val = some a.ticket
  method : j.source.name = call.inv.entry.name
  payload : select p chain r.d.users e (posted r.s r.xs) (events r.xs) =
    some delivery.exchange.localPayload
  initialized : CodeC10ArgumentBrowser.prepare p chain r.d.users a.ticket.key delivery e = some j
  fields : ∃ vs, AssetValues.decode a.ticket.args a.ticket.signature.params = some vs ∧
    values p chain j a = some vs ∧ Bound p chain delivery a.ticket vs e j
  instructions : reissue p chain j r a = some call.inv.ops

variable {p : Profile} {chain : UInt16} {e : Seed} {j : Invocation}
  {r : Run n Word} {call : Call n} {a : Approval n} {req : Accepted}
  {delivery : Delivery (r.p.context a.ticket.key)}

theorem paid (abi : AssetABI.Complete r.m.entries all)
    (one : posted r.s r.xs = [batch call])
    (approved : Approved r.d (batch call) a)
    (id : call.tag = some (a.ticket.key,req))
    (hit : Event.send a.ticket.key (.browser delivery) ∈ events r.xs)
    (sent : req.val = delivery.sent.req)
    (pass : start p chain r.d.users e r.s r.xs = some j) :
    Paid p chain e j r call a req delivery := by
  have restored := WriterBody.restored approved id
  have tag : (batch call).tag = some (a.ticket.key,req.val) := by rw [batch,id]; rfl
  obtain ⟨payload,initialized⟩ := CodeC10ArgumentSelection.prepared one tag hit sent pass
  obtain ⟨_,_,_,root,issued⟩ := approved
  obtain ⟨vs,decode,ops⟩ := issued.issued
  have arg := CodeC10ArgumentBrowser.bound abi issued.valid (t := a.ticket) (vs := vs)
    decode (sent ▸ restored) initialized
  obtain ⟨_,_,_,_,_,state,ran,back,_⟩ := arg.args
  have recovered : values p chain j a = some vs := by
    rw [values,ran]
    exact back
  refine ⟨restored,arg.root.symm.trans (issued.valid.name.symm.trans root),payload,
    initialized,⟨vs,decode,recovered,arg⟩,?_⟩
  rw [reissue,recovered]
  exact ops

end SoraSwap.CodeC10ArgumentPayment
