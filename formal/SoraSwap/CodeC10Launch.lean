/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Issue

/-! At the two supply operations, distinguish the arguments observed
during TLV publication from the complete argument list of the service.
Only the latter includes registration constants. -/
namespace SoraSwap.CodeC10Launch
open CodeC10Policy (Loaded)
open CodeC10Issue (registration issuance)
open CodeC10Issue (History sameHistory)
open CodeC10Visible (observe)
open CodeSelection (Algebra eval)
open CodePublish (Primitives frame)
open CodeDelivery (Preserves values)
open CodePolicy (number)
open CodeFacts (Bank)
open CodeCatalog (Card)

variable {α β γ : Type}

structure Inputs (β : Type) where
  arg : Nat → β
  factory : β
  sale : β
  spec : β
  once : β

abbrev Packet (β : Type) := List β × List β

def registered (v : Inputs β) : Packet β :=
  ([v.arg 2,v.arg 1],[v.arg 2,v.sale,v.spec,v.once,v.arg 1])

def minted (v : Inputs β) : Packet β :=
  ([v.factory,v.arg 2,v.arg 5],[v.factory,v.arg 2,v.arg 5])

structure Frame (α β : Type) where
  a : Algebra α
  p : Primitives α
  view : α → β

structure Reads (s : Bank) (r : Frame α β) (v : Inputs β) : Prop where
  table : ∀ i n, s (.reg i) = some (.param n) → r.view (r.a.reg i) = v.arg n

structure Execution (x : Loaded) (reg mint : Frame α β) (v : Inputs β) : Prop where
  path : ∃ b ps, History x.file 4101 b ps ∧ Reads b mint v ∧
    ∀ a, ps[13]? = some (4087,a) → Reads a reg v
  constants : reg.view (reg.p.literal 69) = v.sale ∧
    reg.view (reg.p.number 29) = v.spec ∧ reg.view (reg.p.number 1) = v.once
  account : mint.view (eval mint.a (CodeOrigin.term (.state 25 26))) = v.factory
  keepR : Preserves CodeC10Issue.registration reg.a reg.p reg.view
  keepM : Preserves CodeC10Issue.issuance mint.a mint.p mint.view

variable {files : List Loaded} {x : Loaded} {c : Card}
  {reg mint : Frame α β} {v : Inputs β}

theorem logged (writers : CodeC10Entry.Verified files) (mem : x ∈ files)
    (card : c ∈ CodeC10Entry.cards x) (r : Frame α β)
    (keep : Preserves c r.a r.p r.view) :
    ∃ b, observe x.file c r.a r.p r.view =
      some ((values c r.a).map r.view,
        (CodeC10Publish.original (number c.op) r.p b).map r.view) ∧
        CodePublish.inputs (number c.op) b = values c r.a := by
  obtain ⟨_,checked⟩ := CodeC10Entry.find writers.checked mem
  obtain ⟨selected,packet,_⟩ := checked.operands c card
  obtain ⟨b,t,prepared,_,ran,log,result⟩ := CodeC10Origin.delivered selected packet r.a r.p
  have preserved := result.preserves β r.view (by rw [log]; exact keep)
  refine ⟨b,?_,result.order.symm.trans log⟩
  simp only [observe,prepared,ran,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    log,values,preserved]

def packets (x : Loaded) (reg mint : Frame α β) :=
  (observe x.file registration reg.a reg.p reg.view,observe x.file issuance mint.a mint.p mint.view)

theorem exactPackets (writers : CodeC10Entry.Verified files) (mem : x ∈ files)
    (ok : CodeC10Issue.Verified x) (run : Execution x reg mint v) :
    packets x reg mint = (some (registered v),some (minted v)) := by
  obtain ⟨b,ps,reached,dst,prior⟩ := run.path
  obtain ⟨_,a,position,seen,same,domain,supply⟩ := sameHistory ok reached
  have src := prior a position
  have asset := (ok.register a (CodeC10Issue.forget seen)).1
  have token := same.trans asset
  have h := CodeC10Issue.catalog
  obtain ⟨r,first,regArgs⟩ :=
    logged writers mem (CodeC10Entry.member.mpr ⟨h.1,ok.owned.symm⟩) reg run.keepR
  obtain ⟨m,second,mintArgs⟩ :=
    logged writers mem (CodeC10Entry.member.mpr ⟨h.2.1,ok.owned.symm⟩) mint run.keepM
  unfold packets
  rw [first,second]
  change [r 9,r 23] = [reg.a.reg 9,reg.a.reg 23] at regArgs
  simp only [List.cons.injEq,and_true] at regArgs
  have eq : CodeC10Publish.original (number issuance.op) mint.p m = values issuance mint.a := mintArgs
  rw [eq]
  change (some ([reg.view (reg.a.reg 9),reg.view (reg.a.reg 23)],
      [reg.view (r 9),reg.view (reg.p.literal 69),reg.view (reg.p.number 29),
       reg.view (reg.p.number 1),reg.view (r 23)]),
    some ([mint.view (eval mint.a (CodeOrigin.term (.state 25 26))),mint.view (mint.a.reg 9),
      mint.view (mint.a.reg 6)],_)) = _
  rw [regArgs.1,regArgs.2,src.table _ _ asset,src.table _ _ domain,run.constants.1,
    run.constants.2.1,run.constants.2.2,run.account,dst.table _ _ token,dst.table _ _ supply]
  have mintList : (values issuance mint.a).map mint.view = (minted v).2 := by
    change [mint.view (eval mint.a (CodeOrigin.term (.state 25 26))),mint.view (mint.a.reg 9),
      mint.view (mint.a.reg 6)] = _
    rw [run.account,dst.table _ _ token,dst.table _ _ supply]
    rfl
  rw [mintList]
  rfl

theorem independent (writers : CodeC10Entry.Verified files) (mem : x ∈ files)
    (ok : CodeC10Issue.Verified x) (left : Execution x reg mint v)
    {r m : Frame γ β} {w : Inputs β} (right : Execution x r m w)
    (same : v.arg 1 = w.arg 1 ∧ v.arg 2 = w.arg 2 ∧ v.arg 5 = w.arg 5 ∧
      v.factory = w.factory ∧ v.sale = w.sale ∧ v.spec = w.spec ∧ v.once = w.once) :
    packets x reg mint = packets x r m := by
  obtain ⟨domain,asset,supply,factory,sale,spec,once⟩ := same
  rw [exactPackets writers mem ok left,exactPackets writers mem ok right]
  simp [registered,minted,domain,asset,supply,factory,sale,spec,once]

end SoraSwap.CodeC10Launch
