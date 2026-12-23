/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Upstream

/-!
Relate computed helper operands to the state immediately before the
computation. The interpreter checks its success condition. A host still
interprets the lookup or conversion, and must identify the register and
memory state of the execution that reached selection.
-/
namespace SoraSwap.CodeC10Expressions
open CodeC10Computed (Kind card execute selection Host Memory ready success record market quantity)
open CodeC10Upstream (Computations)
open CodeC10Launch (Frame)
open CodeC10Policy (Loaded)
open CodeC10Events (Event Valid)
open CodeC10Helper (pending)
open CodeSelection (Algebra)
open CodeCatalog (Card)

variable {files : List Loaded} {bundle : List AssetAccess.Entry} {table : CodeC10Dispatch.Table}
  {x : Loaded} {k : Kind} {c : Card} {r : Frame Nat String} {src : String → String}

def Meaning (k : Kind) (h : Host) (regs : Nat → Nat) (m : Memory) (view : Nat → String) (src : String → String) :=
  match k with
  | .margin => view (market h m (regs 31) (regs 24)) = src "collateral_asset"
  | .perps => view (quantity h (regs 8)).1 = src "checked_quantity(amount)"

def Trace (x : Loaded) (k : Kind) (r : Frame Nat String) (src : String → String) :=
  ∃ a h regs m,
    r.a = selection a (execute x.file k h regs m) ∧
    success (execute x.file k h regs m) ∧ Meaning k h regs m r.view src

theorem names :
    pending (card .margin) = [("collateral_asset",.load 20 8)] ∧
    pending (card .perps) = [("checked_quantity(amount)",.reg 7)] := by
  simp only [pending, CodeC10Computed.catalog.2.1, CodeC10Computed.catalog.2.2.1]
  exact ⟨rfl,rfl⟩

attribute [local irreducible] CodeC10Computed.execute

theorem selected (ok : CodeC10Computed.Verified x k) (a : Algebra Nat)
    (h : Host) (regs : Nat → Nat) (m : Memory) (view : Nat → String)
    (p : CodePublish.Primitives Nat) (meaning : Meaning k h regs m view src) :
    let s := execute x.file k h regs m
    (success s ↔ ready h regs k) ∧
    Computations (card k) ⟨selection a s,p,view⟩ src := by
  cases k with
  | margin =>
    obtain ⟨guard,_,_,value,_⟩ := CodeC10Computed.margin h regs m ok
    refine ⟨guard,?_⟩
    intro arg used
    rw [names.1,List.mem_singleton] at used
    subst arg
    exact (congrArg view value).trans meaning
  | perps =>
    obtain ⟨guard,_,_,_,value⟩ := CodeC10Computed.perps h regs m ok
    refine ⟨guard,?_⟩
    intro arg used
    rw [names.2,List.mem_singleton] at used
    subst arg
    exact (congrArg view value).trans meaning

theorem computed (ok : CodeC10Computed.Verified x k) (trace : Trace x k r src) :
    Computations (card k) r src ∧ ∃ a h regs m,
      r.a = selection a (execute x.file k h regs m) ∧ ready h regs k ∧ Meaning k h regs m r.view src := by
  obtain ⟨a,h,regs,m,link,ran,meaning⟩ := trace
  obtain ⟨valid,inputs⟩ := selected ok a h regs m r.view r.p meaning
  refine ⟨?_,a,h,regs,m,link,valid.mp ran,meaning⟩
  intro pair used
  rw [link]
  exact inputs pair used

variable {e : Event Nat String}

/-- Only the two checked expressions require a computation trace. -/
def Executions (e : Event Nat String) (src : String → String) :=
  ∀ k, e.card = card k → Trace e.image k e.machine src

theorem supplied (ok : CodeC10Coverage.Verified files bundle table) (valid : Valid files e)
    (helper : CodeC10Helper.helper e.card = true) (host : Executions e src) :
    Computations e.card e.machine src := by
  intro arg used
  have nonempty : pending e.card ≠ [] := List.ne_nil_of_mem used
  have member := CodeC10Entry.member.mp valid.record
  have computedCard : e.card ∈ [card .margin,card .perps] := by
    rw [← CodeC10Computed.catalog.1]
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨member.1,helper⟩,by simp [nonempty]⟩
  have tag : ∃ k, e.card = card k := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at computedCard
    exact computedCard.elim (fun eq => ⟨.margin,eq⟩) (fun eq => ⟨.perps,eq⟩)
  obtain ⟨k,eq⟩ := tag
  have checked := ok.computed _ valid.file k (member.2.symm.trans (congrArg Card.owner eq))
  have h := (computed checked (host k eq)).1
  rw [← eq] at h
  exact h arg used

theorem opening (ok : CodeC10Coverage.Verified files bundle table) (valid : Valid files e)
    (helper : CodeC10Helper.helper e.card = true) (saved : CodeC10Upstream.Saved e src)
    (host : Executions e src) : CodeDelivery.Opening e.card e.machine.a e.machine.view src :=
  CodeC10Upstream.saved ok valid helper saved (supplied ok valid helper host)

end SoraSwap.CodeC10Expressions
