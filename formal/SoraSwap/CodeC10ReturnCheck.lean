/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ReturnAccess

/-! Admit a delivered result against the child's remaining gas and
effective labels. Reconstruct the schema, packet, pointer bytes, record
and costs from the same invocation used for delivery. -/
namespace SoraSwap.CodeC10ReturnCheck
open CodeC10DeliverySchema (Kind plan Matches)
open CodeC10DeliveryCheck (Certified Delivery)
open CodeC10DeliveryPacket (collect)
open CodeC10ArgumentHeap (Cursor)
open CodeC10GuestCalls (Invocation place)
open CodeC10GuestHistory (Occurrence)
open CodeC10GuestIsolation (Same outputs)
open CodeC10ChildTree (Env)
open CodeC10ReturnAccess (Source Target Checked checked)
open CodeC10ReturnFrame (schema record digest recovered schemaLength recordLength)
open CodeC10ReturnRecord (widths schemaSize size limit restore)
open CodeC10ReturnGas (Grant Valid Charges assess calculated required childSpent actual refund paid)
open NoritoChecksum (Bytes)
open IdSyntax (Profile)

structure Snapshot where
  source : Source
  target : Target
  gas : Grant

def check (p : Profile) (v : Occurrence) (k : Invocation) (c : Cursor) (s : Snapshot) := do
  let ks ← plan k.source.name
  let packet ← k.done
  let xs ← collect p k ks
  guard (CodeC10ReturnAccess.check s.source s.target c v packet xs)
  guard (Valid s.gas)
  assess (schemaSize ks) s.gas.remaining (widths xs)

structure Admission (v : Occurrence) (k : Invocation) (c : Cursor) (s : Snapshot)
    (ks : List Kind) (xs : List Bytes) (bill : Charges) : Prop where
  publicInput : ∃ packet, k.done = some packet ∧ Checked s.source s.target c v packet xs
  schemaBytes : CodeC10DeliverySchema.schema ks = 1 :: CompactField.pack (CodeC10ReturnRecord.schemaBody ks)
  within : (record ks xs).length ≤ limit
  recovered : restore (record ks xs) = (digest ks,xs)
  allowance : Valid s.gas
  costs : bill = calculated (schema ks).length (widths xs)
  funded : required (schema ks).length (widths xs) ≤ s.gas.remaining
  charged : actual s.gas bill = s.gas.boundary + childSpent s.gas + bill.total
  bounded : actual s.gas bill ≤ s.gas.reserved
  conserved : refund s.gas bill + actual s.gas bill = s.gas.before
  returned : refund s.gas bill = s.gas.before - s.gas.reserved + (s.gas.remaining - bill.total)
  ceiling : refund s.gas bill ≤ s.gas.limit

def Authorized (p : Profile) (env : Env) (j : Invocation) (v : Occurrence) (k : Invocation)
    (c : Cursor) (s : Snapshot) (bill : Charges) :=
  ∃ cs site ks xs b o, ((j.image.file,j.image.directory),cs) ∈
      (CodeC10Dispatch.rows env.files).zip env.table ∧
    site ∈ cs ∧ site.site.pc = (place j v).pc ∧ k.source.name = site.site.name ∧
    k.image.directory[site.ordinal]? = some k.root ∧
    Matches j.image.file site k.image k.root ks ∧
    v.cut < j.steps ∧ v.regs = b.before ∧ Delivery p j v k c ks xs b o ∧
    Admission v k c s ks xs bill

variable {p : Profile} {env : Env} {j k d : Invocation} {v : Occurrence}
    {c : Cursor} {s : Snapshot} {bill : Charges} {ks : List Kind} {xs : List Bytes}

theorem accepted (selected : plan k.source.name = some ks) (collected : collect p k ks = some xs)
    (ok : check p v k c s = some bill) : Admission v k c s ks xs bill := by
  simp only [check,selected,bind,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,rfl,packet,done,_,found,_,access,_,allowance,price⟩ := ok
  cases Option.some.inj (found.symm.trans collected)
  simp [guard] at access allowance
  obtain ⟨_,fits,funded,cost⟩ := CodeC10ReturnGas.exact.mp price
  obtain ⟨spent,bound,total,back,cap⟩ := paid allowance price
  refine ⟨⟨packet,done,checked access⟩,CodeC10ReturnRecord.descriptor ks,?_,recovered ks fits,
    allowance,?_,?_,spent,bound,total,back,cap⟩
  · rwa [recordLength]
  · rwa [schemaLength]
  · rwa [schemaLength]

theorem authorized (proof : Certified p env j v k c) (ok : check p v k c s = some bill) :
    Authorized p env j v k c s bill := by
  obtain ⟨cs,site,ks,xs,b,o,pair,mem,pc,name,ordinal,types,live,regs,delivery⟩ := proof
  exact ⟨cs,site,ks,xs,b,o,pair,mem,pc,name,ordinal,types,live,regs,delivery,
    accepted delivery.selected delivery.collected ok⟩

theorem unchanged (child : Same k d) : check p v k c s = check p v d c s := by
  have name : k.source.name = d.source.name := by cases child; rfl
  have eq : collect p k = collect p d := funext (fun _ => CodeC10DeliveryPacket.collection child)
  rw [check,check,name,(outputs child).1,eq]

end SoraSwap.CodeC10ReturnCheck
