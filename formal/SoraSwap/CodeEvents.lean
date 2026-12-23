/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOrigins

/-!
An observer records the operation and interpreted final arguments at
each principal instruction. Each occurrence must have a history in a
checked file. The observer can distinguish order, repetition, omissions
and different values, but sees no site identifiers or intermediate state.
-/
namespace SoraSwap.CodeEvents
open CodeCatalog (Card book)
open CodeImage (text Root)
open CodePolicy (Loaded number)
open CodeSelection (Algebra)
open CodeDelivery (values observe Preserves)
open CodeTargets (Hash Directory)

structure Event (α β : Type) where
  image : Loaded
  card : Card
  entry : Root
  stack : List Nat
  prior : List Nat
  inputs : Algebra α
  host : CodePublish.Primitives α
  view : α → β

structure Constants (β : Type) where
  sale : β
  spec : β
  once : β

variable {α β γ : Type} {files : List Loaded} {bundle : List AssetAccess.Entry}
  {hash : Hash} {dir : Directory} {literals : Constants β}

def disclosed (e : Event α β) :=
  (e.card.op,(values e.card e.inputs).map e.view)

def observed (e : Event α β) :=
  (e.card.op,observe e.image.file e.card e.inputs e.host e.view)

structure Valid (files : List Loaded) (literals : Constants β) (e : Event α β) : Prop where
  file : e.image ∈ files
  record : e.card ∈ book
  owner : e.card.owner = e.image.file.owner
  root : e.entry ∈ e.image.directory
  path : CodePassage.History (text e.image.file) (e.entry.address / 4) ⟨e.card.pc,e.stack⟩ e.prior
  fetched : CodeFlow.instruction (text e.image.file) e.card.pc = .host (number e.card.op)
  keep : Preserves e.card e.inputs e.host e.view
  fixed : e.card.op = .register → e.view (e.host.literal 99) = literals.sale ∧
    e.view (e.host.number 29) = literals.spec ∧ e.view (e.host.number 1) = literals.once

def Admitted (files : List Loaded) (literals : Constants β) (xs : List (Event α β)) :=
  ∀ e ∈ xs, Valid files literals e

variable {e : Event α β} {f : Event γ β} {xs : List (Event α β)} {ys : List (Event γ β)}

theorem bound (ok : CodeOrigins.Result files bundle hash dir) (h : Valid files literals e) :
    CodeOrigins.Bound e.image e.card := by
  have live := ((e.image.proof.all e.entry h.root).2.2.2.2 _ (CodePassage.run h.path)).1
  have direct : number e.card.op ∈ CodeImage.subjects := by cases e.card.op <;> decide
  obtain ⟨c,b,pc,_⟩ := ok.direct _ h.file _ _ ⟨live,h.fetched,direct⟩
  obtain ⟨mem,owner⟩ := CodeEntry.member.mp b.member
  have eq := CodeOrigins.address mem h.record (owner.trans h.owner.symm) pc
  exact eq ▸ b

theorem one (ok : CodeOrigins.Result files bundle hash dir) (left : Valid files literals e)
    (right : Valid files literals f) : observed e = observed f ↔ disclosed e = disclosed f := by
  simp only [observed,disclosed,Prod.mk.injEq]
  apply and_congr_right
  intro same
  apply CodeExposure.exact (x := e.image) (y := f.image)
    (bound ok left).delivery (bound ok right).delivery same _ left.keep right.keep
  intro registration
  have sale : e.card.op = .register := by cases h : e.card.op <;> simp [h,number] at registration ⊢
  obtain ⟨a,b,c⟩ := left.fixed sale
  obtain ⟨d,g,h⟩ := right.fixed (same.symm.trans sale)
  exact ⟨a.trans d.symm,b.trans g.symm,c.trans h.symm⟩

theorem trace (ok : CodeOrigins.Result files bundle hash dir) (left : Admitted files literals xs)
    (right : Admitted files literals ys) :
    xs.map observed = ys.map observed ↔ xs.map disclosed = ys.map disclosed := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons a rest ih =>
    cases ys with
    | nil => simp
    | cons b more =>
      simp only [List.map_cons,List.cons.injEq]
      exact and_congr (one ok (left a List.mem_cons_self) (right b List.mem_cons_self))
        (ih (fun z h => left z (List.mem_cons_of_mem a h))
          (fun z h => right z (List.mem_cons_of_mem b h)))

/-- Vary the private data, keys or other inputs without restricting how
    control, memory, and even event count may depend on them. Independence
    of the disclosed sequence remains an explicit obligation. -/
theorem independent {Secret : Type} (ok : CodeOrigins.Result files bundle hash dir)
    (runs : Secret → List (Event α β)) (valid : ∀ k, Admitted files literals (runs k)) :
    (∀ i j, (runs i).map observed = (runs j).map observed) ↔
    (∀ i j, (runs i).map disclosed = (runs j).map disclosed) :=
  ⟨fun h i j => (trace ok (valid i) (valid j)).mp (h i j),
    fun h i j => (trace ok (valid i) (valid j)).mpr (h i j)⟩

end SoraSwap.CodeEvents
