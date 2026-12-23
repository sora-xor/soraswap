/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10OwnerTree

/-! Byte provenance and owner checks for each invocation in an accepted
tree, and the checked instruction behind every principal and caller. -/
namespace SoraSwap.CodeC10OwnerEvidence
open CodeC10OwnerTree (Policy Certified)
open CodeC10OwnerMachine (Limits Stage layout execute result)
open CodeC10OwnerJournal (At Verified)
open CodeC10OwnerCursor (output located prior)
open CodeC10OwnerOutput (Source Unwritten Cleared)
open CodeC10Region (inside)
open CodeC10GuestCalls (Invocation place)
open CodeC10GuestHistory (Occurrence)
open CodeC10ChildTree (Output)
open CodeC10DeliveryOutput (Internal)

def Origin (cfg : Limits) (j : Invocation) (u : Stage) :=
  ∀ i, inside output i →
    (Unwritten cfg j.ctx j.root j.regs j.mem j.steps i ∧ u.guest.space.mem i = 0) ∨
    ∃ t a w, t < j.steps ∧ Source cfg j.ctx j.root j.regs j.mem i t a w ∧
      located w.range ∧ prior u.cursor i ∧
      u.guest.space.mem i = w.byteAt (i-w.range.start) ∧
      ∀ t' a' w', Source cfg j.ctx j.root j.regs j.mem i t' a' w' →
        t = t' ∧ a = a' ∧ w = w'

def History (cfg : Limits) (j : Invocation) :=
  ∃ u, execute cfg j.ctx j.root j.regs j.mem j.steps = some u ∧ Origin cfg j u ∧
    ∀ i n s v, i ≤ n → n ≤ j.steps →
      execute cfg j.ctx j.root j.regs j.mem i = some s →
      execute cfg j.ctx j.root j.regs j.mem n = some v →
      CodeC10OwnerBatch.Safe (layout cfg j.ctx) s.cursor v.cursor s.guest.space.mem v.guest.space.mem

def Evidence (policy : Policy) (j : Invocation) (out : Output) :=
  (∀ k, j = k ∨ Internal k out.children → History (policy k.source.name) k) ∧
    ∀ p ∈ out.principals, ∀ site ∈ p.site :: p.callers,
      ∃ k, (j = k ∨ Internal k out.children) ∧ site = place k site.visit ∧
        At (policy k.source.name) k site.visit

variable {cfg : Limits} {j : Invocation} {v : Occurrence} {policy : Policy} {out : Output}

theorem history (ok : Verified cfg j) (clean : Cleared j.mem) : History cfg j := by
  obtain ⟨_,_,done,_⟩ := ok
  simp only [CodeC10OwnerJournal.done,result,bind,Option.bind_eq_some_iff] at done
  obtain ⟨_,_,u,go,_⟩ := done
  exact ⟨u,go,fun _ cell => CodeC10OwnerOutput.origin go clean cell,
    fun _ _ _ _ lt _ earlier later => CodeC10OwnerMachine.interval later earlier lt⟩

theorem step (ok : Verified cfg j) (hit : CodeC10FrameCalls.At j v) : At cfg j v := by
  refine ⟨hit,?_⟩
  obtain ⟨limited,_,done,_⟩ := ok
  simp only [CodeC10OwnerJournal.done,result,bind,Option.bind_eq_some_iff] at done
  obtain ⟨_,_,_,go,_⟩ := done
  obtain ⟨lt,d,u,_,ran,_,_,_,event,_⟩ := hit
  obtain ⟨s,t,first,last,move⟩ := CodeC10OwnerMachine.atStep go lt
  have agree := Option.some.inj (ran.symm.trans (CodeC10OwnerMachine.executed limited first))
  refine ⟨s,t,first,last,?_,move,CodeC10OwnerMachine.interval last first (Nat.le_succ _)⟩
  rw [← agree]
  exact event

theorem evidence (checked : Certified policy j out) (traced : CodeC10FrameTree.Traced j out) :
    Evidence policy j out := by
  refine ⟨fun k mem => history (checked k mem).1 (checked k mem).2,?_⟩
  intro p mem site hit
  obtain ⟨k,whereAt,visit,ran⟩ := traced p mem site hit
  exact ⟨k,whereAt,visit,step (checked k whereAt).1 ran⟩

end SoraSwap.CodeC10OwnerEvidence
