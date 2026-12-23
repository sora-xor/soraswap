/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xAccess
import SoraSwap.CodeC10N3xChecks

/-!
Select each event from the decoded instruction and the current byte
image. The host provides opaque literals and responses to external and
nested services. It does not supply register moves or branch choices.
-/
namespace SoraSwap.CodeC10N3xRuntime
open CodeC10Image (File text)
open CodeC10Control (instruction project)
open CodeC10Memory (State Image Word Models lift)
open CodeC10N3xABI (simple read Op)
open CodeC10N3xDynamic (sh selected)
open CodeC10N3xPath (Node Edge)
open CodeC10N3xMachine (Action Event advance)
open CodeC10N3xOperators (Literal Service)
open CodeC10N3xCondition (Tracked Canonical)
open CodeC10N3xLineage (Agrees)
open CodeC10N3xAccess (Returned HostRead Visited)
open CodeC10N3xBody (frame)
open CodeC10N3xCompute (step ordinary)
open CodeQuotePlan (Request)
open CodeQuoteEval (Inputs Call)

structure Host where
  literal : Nat → Word
  service : Nat → Nat → Image → Image
  resume : Nat → Nat → Image → Option Image

def event (h : Host) (f : File) (i : Nat) (z : Image) : Option Event :=
  match instruction (text f) i with
  | .host id => some (.service (h.service i id z))
  | .call j => (h.resume i j z).map Event.resume
  | .next =>
    match read f i with
    | some (.literal 0x34 _ k) => some (.literal (h.literal k))
    | _ => some .localStep
  | _ => some .localStep

def tick (h : Host) (f : File) (i : Nat) (z : Image) :=
  (event h f i z).bind (advance f i z)

structure Faithful (h : Host) (f : File) (e : Inputs) (r : Request) (sub : Call)
    (b : Word) (decode : Word → Option Nat) (p u : Node) (s : State) (z : Image) : Prop where
  load : ∀ op, simple f p.pc = some op → HostRead e r decode p s op
  literal : ∀ d k, read f p.pc = some (.literal 0x34 d k) → Literal e r decode p k (h.literal k)
  service : ∀ id, read f p.pc = some (.syscall id) →
    Service e r b decode p s (lift (h.service p.pc id z)) id
  resume : ∀ j, instruction (text f) p.pc = .call j →
    ∃ reply, h.resume p.pc j z = some reply ∧
      Returned f e r sub b decode p u s (lift reply) j
  words : Canonical decode p s

variable {f : File} {e : Inputs} {r : Request} {sub : Call} {p u : Node} {s first : State}
  {b : Word} {decode : Word → Option Nat} {z : Image} {h : Host} {i j : Nat} {op : Op}

theorem simpleEvent (h : Host) (z : Image) (hit : simple f i = some op) :
    event h f i z = some .localStep := by
  rw [event,CodeC10N3xEffects.fallsThrough hit]
  have code := CodeC10N3xEffects.decoded hit
  cases op with
  | imm =>
    obtain ⟨_,lit,_⟩ := code
    rw [lit]
    rfl
  | add | load | store =>
    unfold CodeC10N3xEffects.Decoded at code
    rw [code]

theorem ordinaryCase {st : CodeQuoteIR.State} {ins : CodeC10Word.Inst}
    (hit : read f p.pc = some ins) (go : ordinary f (sh r.order) p.state ins = some st) :
    (∃ op, simple f p.pc = some op) ∨
    (∃ d k, ins = .literal 0x34 d k) ∨ (∃ d x, ins = .immediate 0x23 d x 1) := by
  simp only [simple,hit,Option.bind_eq_bind,Option.bind_some]
  unfold ordinary at go
  split at go
  · rename_i src base n
    cases n <;> simp [guard,Option.bind_eq_some_iff] at go ⊢
  · rename_i d x n
    cases n <;> simp [guard,Option.bind_eq_some_iff] at go ⊢
    exact ⟨_,rfl⟩
  · exact .inr (.inl ⟨_,_,rfl⟩)
  · obtain ⟨value,number,_⟩ := Option.bind_eq_some_iff.mp go
    exact .inl ⟨_,Option.map_eq_some_iff.mpr ⟨value,number,rfl⟩⟩
  · exact .inl ⟨_,rfl⟩
  · exact .inr (.inr ⟨_,_,rfl⟩)
  · contradiction

open CodeC10N3xAmounts (writesBegin)

theorem decoding (edge : Edge f (sh r.order) e sub r.args p u) :
    p.pc ≠ writesBegin r.order ∧
    ∃ ins, read f p.pc = some ins ∧ (instruction (text f) p.pc = .next →
      ∃ st, ordinary f (sh r.order) p.state ins = some st) := by
  obtain ⟨a,h,pc⟩ := CodeC10N3xControl.moved edge
  simp only [step,(selected r.order).2.2.2] at h
  simp [guard,Option.bind_eq_some_iff] at h
  have go := h.2
  split at go
  · simp [Option.bind_eq_some_iff] at go
    obtain ⟨_,_,_,rfl⟩ := go
    contradiction
  · obtain ⟨ins,word,body⟩ := Option.bind_eq_some_iff.mp go
    refine ⟨by assumption,ins,word,fun flow => ?_⟩
    rw [instruction,CodeC10Control.control,word] at flow
    change project p.pc ins = _ at flow
    rw [flow] at body
    obtain ⟨st,ok,_⟩ := Option.bind_eq_some_iff.mp body
    exact ⟨st,ok⟩

theorem syscall {ins : CodeC10Word.Inst} {id : Nat} (hit : read f i = some ins)
    (flow : instruction (text f) i = .host id) : read f i = some (.syscall id) := by
  rw [hit]
  unfold CodeC10N3xABI.read at hit
  rw [instruction,CodeC10Control.control,hit] at flow
  change project i ins = _ at flow
  cases ins <;> simp [project,CodeC10Control.jump,CodeC10Control.target] at flow
  all_goals repeat' first | split at flow | contradiction | cases flow; rfl

theorem action (edge : Edge f (sh r.order) e sub r.args p u)
    (vis : Visited f r.order p) (active : frame r.order b s)
    (schedule : CodeC10N3xCondition.Visited f r.order p) (tracked : Tracked e r p s)
    (prior : Agrees e r b decode p s) (env : Faithful h f e r sub b decode p u s z) :
    ∃ ev t y, event h f p.pc z = some ev ∧ Action f e r sub b decode first p u s z ev t y := by
  obtain ⟨ins,word,normal⟩ := (decoding edge).2
  have next := CodeC10N3xControl.successor edge
  cases flow : instruction (text f) p.pc with
  | bad | halt | ret => simp [CodeC10Authority.next,flow,CodeFlow.edges] at next
  | next =>
    obtain ⟨st,go⟩ := normal flow
    rcases ordinaryCase word go with ⟨op,code⟩ | ⟨d,k,rfl⟩ | ⟨d,x,rfl⟩
    · rw [simpleEvent _ _ code]
      obtain ⟨readable,ok⟩ := CodeC10N3xAccess.reads (first := first)
        (CodeC10N3xAccess.classified vis edge code) active (env.load _ code)
      exact ⟨_,_,_,rfl,.plain code readable ok⟩
    · simp only [event,flow,word]
      exact ⟨_,_,_,rfl,.literal word (env.literal _ _ word)⟩
    · simp only [event,flow,word]
      exact ⟨_,_,_,rfl,.negate word⟩
  | jump j =>
    simp only [event,flow]
    exact ⟨_,_,_,rfl,.jump flow⟩
  | branch j =>
    obtain ⟨op,x,delta,code,_⟩ := CodeC10N3xControl.decodedBranch edge flow
    simp only [event,flow]
    exact ⟨_,_,_,rfl,.branch flow code
      (CodeC10N3xCondition.condition schedule tracked env.words prior edge code flow)⟩
  | host id =>
    have code := syscall word flow
    simp only [event,flow]
    exact ⟨_,_,_,rfl,.service code (env.service _ code)⟩
  | call j =>
    obtain ⟨reply,hit,back⟩ := env.resume _ flow
    simp only [event,flow,hit,Option.map_some]
    exact ⟨_,_,_,rfl,.resume flow (CodeC10N3xAccess.restore vis back)⟩

end SoraSwap.CodeC10N3xRuntime
