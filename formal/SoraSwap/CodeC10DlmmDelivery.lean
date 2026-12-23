/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DlmmChild

/-! A routed quantity at three boundaries. Check the pool's result,
the caller's relocated bytes at the very next step, and the router's
own return. Allocation cursors and effective privacy labels at these
boundaries come from the host. The pointers may differ. -/
namespace SoraSwap.CodeC10DlmmDelivery
open CodeC10DlmmChild (Dispatch)
open CodeC10ReturnAccess (Source Target writable publicInputs clear Public)
open CodeC10ArgumentHeap (Cursor Output)
open CodeC10ArgumentBytes (envelope slice)
open CodeC10Guest (setup initial run release execute)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestHistory (Occurrence)
open CodeC10GuestDisclosure (contents)
open CodeC10DeliverySchema (plan)
open CodeC10DeliveryCheck (verify Delivery)
open CodeC10DeliveryPacket (Boundary)
open CodeC10DeliveryWrite (block)
open CodeC10ChildRequest (equalBytes)
open CodeC10PoolRead (read decode)
open CodeC10BytePC (Word)
open StateCell (Codec)
open SigningFiles (Bytes)

structure Evidence where
  router : Source
  cursor : Cursor
  target : Target

/-- Read the verifier's relocation of the single result. This also
checks that the new allocation misses the caller's private ranges. -/
def check (codec : Codec) (j k : Invocation) (h : Dispatch) (proof : Evidence)
    (amount : Nat) (packet : Bytes) : Option Bytes := do
  let vs ← j.calls
  let v ← vs[h.index]?
  guard (plan k.source.name = some [.quantity])
  guard (proof.target.stackTop = CodeC10Guest.top j.ctx.gas)
  guard (writable proof.target proof.cursor v 1 && publicInputs proof.target)
  let o ← verify codec.profile j v k proof.cursor
  let ptr ← o.words[0]?
  guard (envelope o.mem ptr.toNat = some packet)
  guard (clear proof.target.labels (block ptr packet))
  let d ← setup j.ctx j.root j.regs
  let u ← run j.ctx j.steps (initial j.ctx j.root j.regs j.mem d)
  let w ← release j.ctx d u
  guard (decode codec proof.router w u.space.mem = some (amount,packet))
  return contents w ++ packet

variable {codec : Codec} {src : Source} {j k : Invocation} {h : Dispatch}
    {proof : Evidence} {v : Occurrence} {amount : Nat} {packet raw : Bytes}
    {b : Boundary} {o : Output} {ptr : Word} {xs : List Bytes}

/-- Recover the captured canonical quantity from the allocation
reconstructed by the delivery verifier, without replaying the child. -/
theorem relocated {profile : IdSyntax.Profile} {cursor : Cursor}
    (sent : Delivery profile j v k cursor [.quantity] xs b o)
    (first : o.words[0]? = some ptr) (bytes : envelope o.mem ptr.toNat = some packet) :
    xs = [packet] ∧ b.read ((b.before 14).toNat) = some ptr ∧ equalBytes b.port ptr packet := by
  have values := sent.installed.values
  obtain ⟨data,w,hit,read,canonical,content⟩ := values.point 0 .quantity rfl
  obtain ⟨x,valid,_,eq⟩ := canonical
  obtain ⟨_,atPtr,_,_,_,_,copied⟩ := sent.installed.layout.copied _ _ hit
  cases Option.some.inj (atPtr.symm.trans first)
  have present : slice o.mem ptr.toNat data.length = data := by
    apply List.ext_getElem (CodeC10ArgumentBytes.length ..)
    intro i left right
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem left,CodeC10ArgumentBytes.atIndex _ _ right]
    rw [(copied i right).2.2]
  have parsed := PointerEnvelope.exact.mpr ⟨NumericFrame.fits valid,eq⟩
  have short : data.length ≤ 336 := by
    rw [← eq]
    exact Nat.le_trans (NumericFrame.bounds valid).2.2.1 (by decide)
  have same := CodeC10ArgumentBytes.accepted parsed short present
  cases Option.some.inj (same.symm.trans bytes)
  have size : xs.length = 1 := values.length
  have address := sent.installed.positions 0 (by omega)
  rw [first] at address
  cases Option.some.inj (read.symm.trans address)
  refine ⟨?_,by simpa [CodeC10DeliveryWrite.read] using address,content⟩
  cases xs with
  | nil => contradiction
  | cons a as => simp at size hit; rw [hit,size]

theorem publication (childRead : read codec src k.ctx k.root k.regs k.mem k.steps =
      some (amount,packet))
    (access : writable proof.target proof.cursor v 1 = true ∧ publicInputs proof.target = true) :
    ∃ w u, k.done = some w ∧ execute k.ctx k.root k.regs k.mem k.steps = some u ∧
      CodeC10HubReturn.Output codec src w u.space.mem amount packet ∧
      CodeC10ReturnAccess.Checked src proof.target proof.cursor v w [packet] := by
  obtain ⟨w,u,done,ran,value,found⟩ := CodeC10PoolRead.accepted.mp childRead
  have out := CodeC10PoolRead.quantity (CodeC10PoolRead.decoded.mpr ⟨value,found⟩)
  have ok := CodeC10PoolRead.decoded.mpr ⟨value,found⟩
  simp only [decode,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,table,_,atPtr,_,pointers,_⟩ := ok
  cases Option.some.inj (atPtr.symm.trans found)
  simp [guard] at table pointers
  obtain ⟨target,inputs⟩ := access
  refine ⟨w,u,done,ran,out,CodeC10ReturnAccess.checked ?_⟩
  simp only [CodeC10ReturnAccess.check,List.length_cons,List.length_nil,table,target,pointers,
    inputs,Bool.and_true]

structure Delivered (codec : Codec) (src : Source) (j k : Invocation) (h : Dispatch)
    (proof : Evidence) (amount : Nat) (packet raw : Bytes) : Prop where
  stack : proof.target.stackTop = CodeC10Guest.top j.ctx.gas
  transfer : ∃ vs v b o ptr w u, j.calls = some vs ∧ vs[h.index]? = some v ∧
    v.cut < j.steps ∧ v.regs = b.before ∧
    k.done = some w ∧ execute k.ctx k.root k.regs k.mem k.steps = some u ∧
    CodeC10HubReturn.Output codec src w u.space.mem amount packet ∧
    CodeC10ReturnAccess.Checked src proof.target proof.cursor v w [packet] ∧
    Delivery codec.profile j v k proof.cursor [.quantity] [packet] b o ∧
    o.words[0]? = some ptr ∧ b.read ((v.regs 14).toNat) = some ptr ∧
    Public proof.target.labels (block ptr packet) ∧ equalBytes b.port ptr packet
  router : ∃ w u, j.done = some w ∧ execute j.ctx j.root j.regs j.mem j.steps = some u ∧
    CodeC10HubReturn.Output codec proof.router w u.space.mem amount packet ∧
    raw = contents w ++ packet

theorem checked {files bundle table resolve side input minimum}
    (link : CodeC10DlmmChild.Checked files bundle table resolve j h side input minimum k)
    (childRead : read codec src k.ctx k.root k.regs k.mem k.steps = some (amount,packet))
    (ok : check codec j k h proof amount packet = some raw) :
    Delivered codec src j k h proof amount packet raw := by
  obtain ⟨_,_,_,vs,v,ran,hit,_,_,_,_,_,_,_,_,live,_⟩ := link
  simp only [check,ran,hit,bind,pure,Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,schema,_,top,_,access,o,go,ptr,first,_,bytes,_,free,d,frame,u,run,table,
    closed,_,result,rfl⟩ := ok
  simp [guard] at schema top access bytes free result
  obtain ⟨_,xs,b,sent⟩ := CodeC10DeliveryCheck.delivered go
  cases Option.some.inj (sent.selected.symm.trans schema)
  obtain ⟨rfl,word,content⟩ := relocated sent first bytes
  obtain ⟨w,state,done,executed,out,pub⟩ := publication (proof := proof) childRead access
  have regs : v.regs = b.before := by
    obtain ⟨s,_,_,atCut,_,_,_,_,rfl⟩ := sent.parent
    cases Option.some.inj (live.state.symm.trans atCut)
    exact live.registers
  rw [← regs] at word
  refine ⟨top,⟨vs,v,b,o,ptr,w,state,ran,hit,live.before,regs,done,executed,out,pub,
    sent,first,word,CodeC10ReturnAccess.clean free,content⟩,table,u,?_,?_,
    CodeC10PoolRead.quantity result,rfl⟩
  · simp only [Invocation.done,CodeC10Guest.result,frame,run,closed,Option.bind_eq_bind,
      Option.bind_some]
  · rw [execute,frame]; exact run

end SoraSwap.CodeC10DlmmDelivery
