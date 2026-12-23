/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Visible

/-!
One bundle covers both negative and positive paths. The same image and
activation witness the mandatory-read criterion and the published data.
Private returns, typed memory and publication semantics are explicit.
-/
namespace SoraSwap.CodeC10Activation
open CodeC10Recipes (entry projected)
open CodeRecipes (Job Goal profile)
open CodeCatalog (Card)
open CodeC10Policy (Loaded)
open CodeResolved (Dependency)
open CodeSelection (Algebra)
open CodePublish (Primitives)
open CodeDelivery (Preserves)
open CodeC10Visible (Reads observe Execution)
open CodeC10Resolved (Site dependencies)
open CodeC10Values (Run)
open CodeC10Origin (start)

structure Verified (files : List Loaded) : Prop where
  selection : CodeC10Entry.Verified files
  facts : CodeC10Track.All files
  reachable : CodeC10Walk.All files
  lookups : CodeC10Data.All files
  ranks : CodeC10Ranks.All files

structure Activation (x : Loaded) (c : Card) (j : Job) (present : Nat → Bool) (g : Goal) : Prop where
  checked : Site x c j present g
  packet : CodeC10Publish.Verified x.file c.pc (CodePolicy.number c.op)
  criterion : (∃ s, Run x.file (profile j present) (entry j) (start c) s) ↔
    ∀ i ∈ j.required, present i = true

variable {files : List Loaded} {x : Loaded} {c : Card} {j : Job} {g : Goal}
  {present : Nat → Bool} {α β γ : Type}

theorem atImage (ok : Verified files) (mem : x ∈ files) (owner : c.owner = x.file.owner)
    (card : c ∈ projected) :
    ∃ j, ∀ found, ∃ g, Activation x c j found g := by
  obtain ⟨m,passed⟩ := CodeC10Entry.find ok.selection.checked mem
  have listed := (List.mem_filter.mp card).1
  obtain ⟨selected,packet,_⟩ := passed.operands c (CodeC10Entry.member.mpr ⟨listed,owner⟩)
  obtain ⟨job,all⟩ :=
    CodeC10Resolved.resolve ok.facts ok.reachable ok.lookups ok.ranks mem selected card
  refine ⟨job,fun found => ?_⟩
  obtain ⟨goal,site⟩ := all found
  exact ⟨goal,site,packet,site.iff_required⟩

def Covered (files : List Loaded) :=
  ∀ c ∈ projected, ∃ x ∈ files, c.owner = x.file.owner ∧
    ∃ j, ∀ found, ∃ g, Activation x c j found g

theorem covered (ok : Verified files) : Covered files := by
  intro card included
  obtain ⟨y,mem,owner⟩ := ok.selection.total card (List.mem_filter.mp included).1
  exact ⟨y,mem,owner,atImage ok mem owner included⟩

theorem exactPacket (ok : Activation x c j present g) {s : CodeFacts.Bank}
    (path : Run x.file (profile j present) (entry j) (start c) s)
    {a : Algebra α} {p : Primitives α} {view : α → β} {meaning : Dependency → β}
    (read : Reads x j s a view meaning) (keep : Preserves c a p view) :
    (∀ i ∈ j.required, present i = true) ∧
    ∃ ds, dependencies j g c = some ds ∧
      observe x.file c a p view = some (ds.map meaning,ds.map meaning) :=
  ⟨ok.criterion.mp ⟨s,path⟩,CodeC10Visible.delivered
    ⟨ok.checked,ok.packet,⟨s,path,read⟩,keep⟩⟩

/-- Varying a password, signing key or other hidden input cannot change
this observer when it leaves the interpreted dependencies unchanged.
The observer sees both the published arguments and the service frame. -/
theorem independent (ok : Activation x c j present g) {s t : CodeFacts.Bank}
    (path : Run x.file (profile j present) (entry j) (start c) s)
    (other : Run x.file (profile j present) (entry j) (start c) t)
    {a : Algebra α} {p : Primitives α} {view : α → β} {meaning : Dependency → β}
    {b : Algebra γ} {q : Primitives γ} {see : γ → β} {interpret : Dependency → β}
    (left : Reads x j s a view meaning) (first : Preserves c a p view)
    (right : Reads x j t b see interpret) (second : Preserves c b q see)
    (agree : ∀ ds, dependencies j g c = some ds → ∀ d ∈ ds, meaning d = interpret d) :
    observe x.file c a p view = observe x.file c b q see := by
  have e : Execution x c j present g a p view meaning :=
    ⟨ok.checked,ok.packet,⟨_,path,left⟩,first⟩
  obtain ⟨ds,hit,iff⟩ := CodeC10Visible.disclosure e
    (show Execution x c j present g b q see interpret from
      ⟨ok.checked,ok.packet,⟨_,other,right⟩,second⟩)
  exact iff.mpr (agree _ hit)

end SoraSwap.CodeC10Activation
