/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ArgumentRecord
import SoraSwap.PayloadBinding
import SoraSwap.WriterBody

/-! Reconstruct the writer ticket from a browser request. Extract the
actual optional record from the transaction's signed executable. Check
the local and draft bytes against the reconstructible call before using
any argument bytes. Profile and chain are the identifier codec inputs. -/
namespace SoraSwap.CodeC10ArgumentBrowser
open CodeC10ArgumentHeap (Cursor Output)
open CodeC10ArgumentStart (bank memory input install start results)
open CodeC10ArgumentRecord (rows restore Encoded Live)
open CodeC10Guest (Context setup execute initial current)
open CodeC10GuestCalls (Invocation)
open CodeC10FrameAccess (Frame)
open CodeC10Region (Memory table)
open CodeC10ControlStep (Bank)
open IdSyntax (Profile)
open AssetValues (Values)
open AssetIntent (Ticket)
open AssetSignatures (all)
open BrowserSubmission (Delivery)
open NoritoChecksum (Bytes)

def unpack (payload : Bytes) : Option CallFrame.Call := do
  let tx ← CallPayload.parse payload
  CallFrame.parse tx.call

structure Transaction {z : SignedCalls.Context} (p : Profile) (d : UInt16)
    (delivery : Delivery z) (t : Ticket) (file : Bytes) (arg : Option Bytes) : Prop where
  generated : MixedBinding.expected p d t = some arg
  image : CallArtifact.literal file = delivery.prep.stable.code.codeHash
  reconstructed : ∃ fee, PayloadBinding.quote delivery = some fee ∧
    PayloadBinding.rebuild p d delivery t file = some (PayloadBinding.parts delivery t file arg fee)
  localCall : unpack delivery.exchange.localPayload = some (CallBinding.make t file arg)
  submitted : unpack delivery.exchange.draft.payload = some (CallBinding.make t file arg)
  identical : delivery.exchange.localPayload = delivery.exchange.draft.payload

variable {p : Profile} {d : UInt16} {z : SignedCalls.Context}
  {delivery : Delivery z} {t : Ticket} {file : Bytes} {arg : Option Bytes}

theorem transaction (checked : PayloadBinding.inspect p d delivery t file = true) :
    ∃ arg, Transaction p d delivery t file arg := by
  simp only [PayloadBinding.inspect,Option.any_eq_true,decide_eq_true_eq] at checked
  obtain ⟨parts,built,left,right⟩ := checked
  have eq := built
  rw [PayloadBinding.rebuild] at built
  split at built
  · cases built
  split at built
  · cases built
  rename_i hash
  obtain ⟨candidate,record,rest⟩ := Option.bind_eq_some_iff.mp built
  split at rest
  case isFalse => cases rest
  rename_i call
  obtain ⟨fee,price,tx⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at tx
  split at tx
  case isFalse => cases tx
  rename_i fits
  cases Option.some.inj tx
  have same := left.symm.trans right
  have localCall : unpack delivery.exchange.localPayload =
      some (CallBinding.make t file candidate) := by
    simp only [unpack,CallPayload.exact.mpr ⟨fits,left⟩,Option.bind_eq_bind,Option.bind_some,
      PayloadBinding.parts]
    exact CallFrame.exact.mpr ⟨call,rfl⟩
  exact ⟨candidate,record,Classical.not_not.mp hash,⟨fee,price,eq⟩,localCall,
    by rw [← same]; exact localCall,same⟩

theorem unique {other : Option Bytes} (h : Transaction p d delivery t file arg)
    (read : unpack delivery.exchange.localPayload = some (CallBinding.make t file other)) :
    arg = other :=
  congrArg CallFrame.Call.arguments (Option.some.inj (h.localCall.symm.trans read))

structure Seed where
  source : AssetAccess.Entry
  ctx : Context
  root : CodeC10Image.Root
  steps : Nat
  cursor : Cursor
  regs : Bank
  mem : Memory

def image (e : Seed) := NoritoChecksum.little e.ctx.image.file.size e.ctx.image.file.raw

def launch (e : Seed) (candidate : Option Bytes) : Option Invocation := do
  let s ← CodeC10Directory.lookup e.ctx.image.file (e.root.address/4)
  let o ← install e.cursor e.mem (rows candidate) s.results
  let j := input o s.results e.regs e.source e.ctx e.root e.steps
  let _ ← setup j.ctx j.root j.regs
  return j

def prepare (p : Profile) (d : UInt16) (users : MultiSigner.Directory) (k : Nat)
    (delivery : Delivery z) (e : Seed) : Option Invocation := do
  let request ← WriterBody.restore users k delivery.sent.req
  guard (request.root = e.source.name ∧ request.method = e.root.method)
  guard (PayloadBinding.inspect p d delivery request (image e))
  let call ← unpack delivery.exchange.localPayload
  launch e call.arguments

variable {e : Seed} {j : Invocation} {vs : Values} {f : Frame}

structure Started (e : Seed) (arg : Option Bytes) (j : Invocation) : Prop where
  frame : ∃ o count f, install e.cursor e.mem (rows arg) count = some o ∧
    j = input o count e.regs e.source e.ctx e.root e.steps ∧
    setup j.ctx j.root j.regs = some f ∧
    table (start o) (rows arg).length = some f.args ∧
    table (results o) count = some f.results ∧ f.words = count ∧
    ∃ ss s, CodeC10Directory.directory e.ctx.image.file = some ss ∧ s ∈ ss ∧
      s.root = e.root.address / 4 ∧ s.args = (rows arg).length ∧ s.results = count

theorem started (go : launch e arg = some j) : Started e arg j := by
  obtain ⟨s,_,rest⟩ := Option.bind_eq_some_iff.mp go
  obtain ⟨o,ok,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨f,ready,endEq⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj endEq
  exact ⟨o,s.results,f,ok,rfl,ready,CodeC10ArgumentStart.entered
    (ctx := e.ctx) (r := e.root) (b := e.regs) ok ready⟩

def Readable (p : Profile) (d : UInt16) (t : Ticket) (vs : Values)
    (arg : Option Bytes) (e : Seed) (j : Invocation) :=
  (∃ o count, j = input o count e.regs e.source e.ctx e.root e.steps ∧
    Live p d t vs arg o count e.regs) ∧
  ∃ state, execute j.ctx j.root j.regs j.mem 0 = some state ∧
    restore p d t.signature.params (current state) state.space.mem = some vs ∧
    CodeC10ArgumentStart.arguments (current state) state.space.mem = some (rows arg)

theorem readable (beginning : Started e arg j) (h : Encoded p d t vs arg) :
    Readable p d t vs arg e j := by
  obtain ⟨o,count,f,ok,rfl,ready,_⟩ := beginning.frame
  have loaded := CodeC10ArgumentRecord.live h e.regs ok
  refine ⟨⟨o,count,rfl,loaded⟩,initial e.ctx e.root (bank o count e.regs) (memory o) f,?_,
    loaded.decoded,loaded.bytes⟩
  rw [execute,ready]
  rfl

structure Bound (p : Profile) (d : UInt16) (delivery : Delivery z) (t : Ticket)
    (vs : Values) (e : Seed) (j : Invocation) : Prop where
  root : t.root = j.source.name
  method : t.method = j.root.method
  args : ∃ arg, Transaction p d delivery t (image e) arg ∧
    Encoded p d t vs arg ∧ Started e arg j ∧ Readable p d t vs arg e j

theorem bound {entries : List AssetAccess.Entry} {network : Bytes}
    {users : MultiSigner.Directory} {k : Nat}
    (abi : AssetABI.Complete entries all) (valid : AssetIntent.Valid network users all t)
    (typed : AssetValues.decode t.args t.signature.params = some vs)
    (ticket : WriterBody.restore users k delivery.sent.req = some t)
    (go : prepare p d users k delivery e = some j) : Bound p d delivery t vs e j := by
  simp only [prepare,ticket,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at go
  obtain ⟨_,names,_,verified,call,parsed,ran⟩ := go
  simp [guard] at names verified
  obtain ⟨arg,tx⟩ := transaction verified
  cases Option.some.inj (parsed.symm.trans tx.localCall)
  have startOk := started (e := e) (arg := arg) ran
  have checked := CodeC10ArgumentRecord.encoded abi valid typed tx.generated
  refine ⟨?_,?_,arg,tx,checked,startOk,readable startOk checked⟩
  · obtain ⟨_,_,_,_,rfl,_⟩ := startOk.frame
    exact names.1
  · obtain ⟨_,_,_,_,rfl,_⟩ := startOk.frame
    exact names.2

end SoraSwap.CodeC10ArgumentBrowser
