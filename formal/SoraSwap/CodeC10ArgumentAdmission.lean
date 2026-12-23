/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ArgumentCatalog

/-! From admission of the signed transaction to a live first frame.
The root fits even the minimum guest stack. This says nothing about the
gas or space needed to continue executing the method. -/
namespace SoraSwap.CodeC10ArgumentAdmission
open CodeC10ArgumentBrowser (Seed launch prepare image Bound Started Readable)
open CodeC10ArgumentRecord (Encoded rows)
open CodeC10ArgumentHeap (Output Valid fresh)
open CodeC10ArgumentStart (install room start results bank)
open CodeC10Guest (setup top)
open CodeC10FrameAccess (Frame floor root)
open CodeC10Directory (lookup descriptor frame)
open CodeC10GuestCalls (Invocation)
open CodeQuoteIR (Shape)
open NoritoChecksum (Bytes)

def first (o : Output) (s : Shape) (gas : Nat) : Frame :=
  ⟨⟨top gas-s.bytes,top gas⟩,⟨start o,start o+8*o.words.length⟩,
    ⟨results o,results o+8*s.results⟩,s.results⟩

theorem stack (gas : Nat) :
    floor + 65536 ≤ top gas ∧ top gas < 2^64 ∧ top gas % 8 = 0 := by
  simp only [top,floor]
  omega

variable {s : Shape} {e : Seed} {o : Output} {xs : List Bytes}

theorem layout (valid : Valid o.cursor) (fits : room o s.results)
    (sz : s.bytes ≤ 65536) (align : s.bytes % 16 = 0) (gas : Nat) :
    root (first o s gas) (top gas) := by
  obtain ⟨a,r⟩ := CodeC10ArgumentStart.tables fits valid
  have h := CodeC10ArgumentStart.layout valid fits
  obtain ⟨enough,limit,aligned⟩ := stack gas
  have size : top gas - (top gas - s.bytes) = s.bytes := by omega
  unfold room at fits
  simp [first,root,CodeC10FrameAccess.layout,size,a,r,CodeC10Region.overlaps,aligned,align]
  unfold floor at *
  exact ⟨⟨⟨⟨⟨⟨decide_eq_true (by omega),limit⟩,by omega⟩,decide_eq_true fits.2.1⟩,
    Or.inr (decide_eq_false (by omega))⟩,Or.inl (decide_eq_false (by omega))⟩,
    Or.inl (decide_eq_false (by omega))⟩

theorem readyWith (found : lookup e.ctx.image.file (e.root.address/4) = some s)
    (valid : Valid o.cursor) (fits : room o s.results)
    (w : s.args = o.words.length) (sz : s.bytes ≤ 65536) (align : s.bytes % 16 = 0) :
    setup e.ctx e.root (bank o s.results e.regs) = some (first o s e.ctx.gas) := by
  obtain ⟨a,r⟩ := CodeC10ArgumentStart.tables fits valid
  obtain ⟨r10,r11,r12,r13⟩ := CodeC10ArgumentStart.registers fits valid e.regs
  have lim := stack e.ctx.gas
  have topReg : ((CodeC10Guest.prepare e.ctx.gas (bank o s.results e.regs)) 31).toNat =
      top e.ctx.gas := by
    simp [CodeC10Guest.prepare,CodeC10WordMemory.put,Nat.mod_eq_of_lt lim.2.1]
  have desc : descriptor e.ctx.image.file (e.root.address/4)
      (CodeC10Guest.prepare e.ctx.gas (bank o s.results e.regs)) = some (first o s e.ctx.gas) := by
    simp only [descriptor,found,Option.bind_some,frame,topReg]
    have le : s.bytes ≤ top e.ctx.gas := by omega
    simp [CodeC10Guest.prepare,CodeC10WordMemory.put,le,r10,r11,r12,r13,w,a,r,first,guard]
  simp [setup,desc,layout valid fits sz align,guard]

theorem ready (found : lookup e.ctx.image.file (e.root.address/4) = some s)
    (ok : install e.cursor e.mem xs s.results = some o)
    (width : s.args = xs.length) (sz : s.bytes ≤ 65536) (align : s.bytes % 16 = 0) :
    setup e.ctx e.root (bank o s.results e.regs) = some (first o s e.ctx.gas) := by
  obtain ⟨valid,written,fits⟩ := CodeC10ArgumentStart.accepted.mp ok
  have packed := CodeC10ArgumentHeap.packed valid written
  exact readyWith found packed.valid fits (width.trans packed.count.symm) sz align

variable {p : IdSyntax.Profile} {d : UInt16} {t : AssetIntent.Ticket}
  {vs : AssetValues.Values} {arg : Option Bytes}

theorem initialized (h : Encoded p d t vs arg)
    (catalog : CodeC10ArgumentCatalog.Matches e.ctx.image e.root t.signature)
    (initial : e.cursor = fresh) :
    ∃ j, launch e arg = some j ∧ Started e arg j ∧ Readable p d t vs arg e j := by
  obtain ⟨s,found,width,lo,hi,sz,align⟩ := catalog.descriptor
  obtain ⟨o,ok⟩ := CodeC10ArgumentRecord.fresh h e.mem ⟨lo,hi⟩
  rw [← initial] at ok
  have entered := ready found ok (width.trans (CodeC10ArgumentRecord.bounds h).1.symm) sz align
  let j := CodeC10ArgumentStart.input o s.results e.regs e.source e.ctx e.root e.steps
  have launched : launch e arg = some j := by
    exact Option.bind_eq_some_iff.mpr ⟨s,found,Option.bind_eq_some_iff.mpr
      ⟨o,ok,Option.bind_eq_some_iff.mpr ⟨_,entered,rfl⟩⟩⟩
  have start := CodeC10ArgumentBrowser.started launched
  exact ⟨j,launched,start,CodeC10ArgumentBrowser.readable start h⟩

def Available (files : List CodeC10Policy.Loaded) (bundle : List AssetAccess.Entry) :=
  ∀ {z : SignedCalls.Context} {p : IdSyntax.Profile} {chain : UInt16} {users : MultiSigner.Directory}
    {k : Nat} {delivery : BrowserSubmission.Delivery z} {t : AssetIntent.Ticket} {network : Bytes}
    {vs : AssetValues.Values} {e : Seed} {payload : Bytes},
    e.source ∈ bundle → CodeC10Chain.Location files e.source e.ctx.image e.root → e.cursor = fresh →
    AssetIntent.Valid network users AssetSignatures.all t →
    AssetValues.decode t.args t.signature.params = some vs →
    WriterBody.restore users k delivery.sent.req = some t →
    CodeC10ArgumentSelection.authorize p chain users k e delivery = some payload →
    ∃ j, prepare p chain users k delivery e = some j ∧
      CodeC10GuestCalls.Origin files bundle j ∧ Bound p chain delivery t vs e j

theorem available {files bundle table}
    (abi : AssetABI.Complete bundle AssetSignatures.all)
    (verified : CodeC10ArgumentCatalog.Verified files)
    (linked : CodeC10Chain.Verified files bundle table) : Available files bundle := by
  intro z p chain users k delivery t network vs e payload member loc initial valid typed ticket auth
  simp only [CodeC10ArgumentSelection.authorize,ticket,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at auth
  obtain ⟨_,names,_,verifiedPayload,_⟩ := auth
  simp [guard] at names verifiedPayload
  obtain ⟨arg,tx⟩ := CodeC10ArgumentBrowser.transaction verifiedPayload
  have enc := CodeC10ArgumentRecord.encoded abi valid typed tx.generated
  have catalog := CodeC10ArgumentCatalog.matching verified linked loc valid.declared
    (valid.name.trans names.1)
  obtain ⟨j,go,started,_⟩ := initialized enc catalog initial
  have loaded : prepare p chain users k delivery e = some j := by
    simp [prepare,ticket,names,verifiedPayload,tx.localCall,CallBinding.make,go,guard]
  refine ⟨j,loaded,?_,CodeC10ArgumentBrowser.bound abi valid typed ticket loaded⟩
  obtain ⟨_,_,_,_,rfl,_⟩ := started.frame
  exact ⟨member,loc⟩

end SoraSwap.CodeC10ArgumentAdmission
