/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ChildTree

/-! Compare the complete observed principal log with the reconstructed
tree, including publication, register arguments and instruction history. -/
namespace SoraSwap.CodeC10ChildJournal
open CodeC10GuestTree (Principal)
open CodeC10GuestJournal (Corresponds)
open CodeC10GuestQueue (Aligned)
open CodeC10Events (Event)
open CodeC10HostFrame (Word release)
open CodeC10ByteTrace (state previous)
open CodePolicy (number)
open CodePublish (frame)
open CodeDelivery (values Preserves)

abbrev Observation := Event Word String

def preserved (e : Observation) :=
  let vs := values e.card e.machine.a
  (List.range vs.length).all fun i => (vs[i]?).any fun v =>
    e.machine.view (e.machine.p.publish i v) == e.machine.view v

def corresponds (p : Principal) (e : Observation) :=
  decide (e.image = p.site.image ∧ e.entry = p.site.root ∧ e.card ∈ CodeC10Entry.cards e.image ∧
    p.site.visit.id = number e.card.op ∧ e.card.pc = p.site.pc ∧
    e.stack = (state p.site.image.file p.site.visit.trail).stack ∧
    e.prior = previous p.site.image.file p.site.visit.trail) &&
    preserved e && (release e).any fun b =>
      frame (number e.card.op) b == frame (number e.card.op) p.site.visit.regs

def compare : List Principal → List Observation → Bool
  | [],[] => true
  | p::ps,e::es => corresponds p e && compare ps es
  | _,_ => false

variable {e : Observation} {p : Principal} {ps : List Principal} {es : List Observation}

theorem preserves : preserved e ↔ Preserves e.card e.machine.a e.machine.p e.machine.view := by
  simp only [preserved,List.all_eq_true,List.mem_range,Option.any_eq_true,beq_iff_eq]
  constructor
  · intro all i v hit
    obtain ⟨u,pos,eq⟩ := all i (List.getElem?_eq_some_iff.mp hit).1
    cases Option.some.inj (hit.symm.trans pos)
    exact eq
  · intro good i lt
    have hit := List.getElem?_eq_getElem lt
    exact ⟨_,hit,good _ _ hit⟩

theorem single : corresponds p e ↔ Corresponds p e ∧ (release e).isSome := by
  simp only [corresponds,Bool.and_eq_true,decide_eq_true_eq,preserves,Option.any_eq_true,
    beq_iff_eq,Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨⟨file,root,card,id,pc,stack,prior⟩,keep⟩,b,done,eq⟩
    refine ⟨⟨file,root,card,id,pc,stack,prior,keep,?_⟩,b,done⟩
    intro u ok
    cases Option.some.inj (ok.symm.trans done)
    exact eq
  · rintro ⟨h,b,ok⟩
    exact ⟨⟨⟨h.file,h.root,h.card,h.id,h.pc,h.stack,h.prior⟩,h.keep⟩,b,ok,h.args b ok⟩

theorem exact : compare ps es ↔ Aligned Corresponds ps es ∧ ∀ e ∈ es, (release e).isSome := by
  induction ps generalizing es with
  | nil =>
    cases es with
    | nil => exact ⟨fun _ => ⟨.nil,by simp⟩,fun _ => rfl⟩
    | cons => exact ⟨by intro h; contradiction,fun h => by cases h.1⟩
  | cons p ps ih =>
    cases es with
    | nil => exact ⟨by intro h; contradiction,fun h => by cases h.1⟩
    | cons e es =>
      rw [compare,Bool.and_eq_true,single,ih]
      constructor
      · rintro ⟨⟨h,ok⟩,align,rest⟩
        exact ⟨.cons h align,by simpa using And.intro ok rest⟩
      · rintro ⟨align,all⟩
        cases align with
        | cons h rest => exact ⟨⟨h,all e List.mem_cons_self⟩,rest,
            fun a hit => all a (List.mem_cons_of_mem e hit)⟩

end SoraSwap.CodeC10ChildJournal
