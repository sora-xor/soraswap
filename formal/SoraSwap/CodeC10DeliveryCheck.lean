/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DeliveryFrame
import SoraSwap.CodeC10ChildTree

/-! From the child's completed result to the caller's next instruction.
The two sides can have different pointers. The very same typed bytes
must be visible at every corresponding position. -/
namespace SoraSwap.CodeC10DeliveryCheck
open CodeC10DeliveryPacket (Boundary collect transfer Completed Taken)
open CodeC10DeliverySchema (plan Matches Kind)
open CodeC10DeliveryValue (Canonical)
open CodeC10DeliveryWrite (read Published check)
open CodeC10DeliveryFrame (Unchanged)
open CodeC10ArgumentHeap (Cursor Output)
open CodeC10ChildTree (Env)
open CodeC10GuestCalls (Invocation place)
open CodeC10GuestHistory (Occurrence)
open CodeC10GuestIsolation (Same)
open CodeC10ChildLaunch (Forwarded)
open CodeC10ChildRequest (equalBytes)
open CodeC10WordMemory (load)
open IdSyntax (Profile)
open NoritoChecksum (Bytes)

def verify (p : Profile) (j : Invocation) (v : Occurrence) (k : Invocation) (c : Cursor) := do
  let ks ← plan k.source.name
  let xs ← collect p k ks
  let b ← transfer j v
  check p c b ks xs

def Relocated (p : Profile) (k : Invocation) (ks : List Kind) (xs : List Bytes)
    (b : Boundary) (o : Output) :=
  ∃ packet u, k.done = some packet ∧ CodeC10DeliveryPacket.state k k.steps = some u ∧
    ∀ (i : Nat) t, ks[i]? = some t → ∃ raw w,
      xs[i]? = some raw ∧ Canonical p t raw ∧
      equalBytes (CodeC10MemoryPort.single u.space) (load packet.byteAt (8*i)) raw ∧
      o.words[i]? = some w ∧ b.read ((b.before 14).toNat + 8*i) = some w ∧
      equalBytes b.port w raw

structure Delivery (p : Profile) (j : Invocation) (v : Occurrence) (k : Invocation)
    (c : Cursor) (ks : List Kind) (xs : List Bytes) (b : Boundary) (o : Output) : Prop where
  selected : plan k.source.name = some ks
  collected : collect p k ks = some xs
  child : Completed p k ks xs
  parent : Taken j v b
  installed : Published p c b ks xs o
  values : Relocated p k ks xs b o
  frame : Unchanged j v b xs c o

variable {p : Profile} {j k a d : Invocation} {v : Occurrence} {c : Cursor} {o : Output}
  {b : Boundary} {ks : List Kind} {xs : List Bytes} {env : Env}

theorem relocated (done : Completed p k ks xs) (pub : Published p c b ks xs o) :
    Relocated p k ks xs b o := by
  obtain ⟨packet,u,ok,_,ran,got⟩ := done
  refine ⟨packet,u,ok,ran,?_⟩
  intro i t hit
  obtain ⟨raw,old,pos,word,valid,data⟩ := got.point i t hit
  simp only [Nat.zero_add,CodeC10DeliveryPacket.slots,Option.some.injEq] at word
  cases word
  obtain ⟨other,w,located,atWord,_,content⟩ := pub.values.point i t hit
  cases Option.some.inj (pos.symm.trans located)
  rw [Nat.zero_add] at atWord
  have lt := (List.getElem?_eq_some_iff.mp pos).1
  exact ⟨raw,w,pos,valid,data,(pub.positions i lt).symm.trans atWord,atWord,content⟩

theorem delivered (go : verify p j v k c = some o) :
    ∃ ks xs b, Delivery p j v k c ks xs b o := by
  simp only [verify,bind,Option.bind_eq_some_iff] at go
  obtain ⟨ks,found,xs,done,b,ran,h⟩ := go
  have child := CodeC10DeliveryPacket.completed done
  have parent := CodeC10DeliveryPacket.taken ran
  have pub := CodeC10DeliveryWrite.published h
  exact ⟨ks,xs,b,found,done,child,parent,pub,relocated child pub,CodeC10DeliveryFrame.unchanged parent pub⟩

def Certified (p : Profile) (env : Env) (j : Invocation) (v : Occurrence) (k : Invocation)
    (c : Cursor) :=
  ∃ cs site ks xs b o, ((j.image.file,j.image.directory),cs) ∈
      (CodeC10Dispatch.rows env.files).zip env.table ∧
    site ∈ cs ∧ site.site.pc = (place j v).pc ∧ k.source.name = site.site.name ∧
    k.image.directory[site.ordinal]? = some k.root ∧
    Matches j.image.file site k.image k.root ks ∧
    v.cut < j.steps ∧ v.regs = b.before ∧ Delivery p j v k c ks xs b o

theorem certified {address e} (verified : CodeC10DeliverySchema.Verified env.files env.table)
    (chain : CodeC10Chain.Verified env.files env.bundle env.table)
    (edge : Forwarded env.files env.bundle env.table env.resolve j v address e k)
    (ok : verify p j v k c = some o) : Certified p env j v k c := by
  obtain ⟨ks,xs,b,proof⟩ := delivered ok
  obtain ⟨cs,site,pair,mem,pc,name⟩ := edge.edge
  obtain ⟨others,pos,ordinal,types⟩ :=
    CodeC10DeliverySchema.target verified chain pair mem edge.origin.location name
  rw [← name,proof.selected] at pos
  cases Option.some.inj pos
  obtain ⟨_,_,_,_,_,_,_,_,_,_,live,_⟩ := edge.handoff
  refine ⟨cs,site,ks,xs,b,o,pair,mem,pc,name,ordinal,types,live.before,?_,proof⟩
  obtain ⟨s,r,u,h,_,_,_,_,rfl⟩ := proof.parent
  cases Option.some.inj (live.state.symm.trans h)
  exact live.registers

theorem unchanged (parent : Same j a) (child : Same k d) :
    verify p j v k c = verify p a v d c := by
  have name : k.source.name = d.source.name := by cases child; rfl
  rw [verify,verify,name,CodeC10DeliveryPacket.unchanged parent]
  have eq : collect p k = collect p d := funext (fun _ => CodeC10DeliveryPacket.collection child)
  rw [eq]

end SoraSwap.CodeC10DeliveryCheck
