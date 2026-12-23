/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10FrameAccess
import SoraSwap.CodeC10ByteTrace
import SoraSwap.CodeC10Policy

/-! Trusted active and completed result words. All byte claims concern
the instant of return. A later public read additionally requires unchanged
memory and descriptor, and the host's public-memory check. -/
namespace SoraSwap.CodeC10FrameReturn
open CodeC10Region (Region Store Memory contains inside ready memory table EqualOn)
open CodeC10FrameAccess (Frame layout child root)
open CodeC10ControlStep (Bank tick fetchAt Outcome)
open CodeC10ByteTrace (Trail bank replay state previous reconstruct)
open CodeC10BytePC (align sentinel Word)
open CodeC10Image (Root)
open CodeC10Policy (Loaded)

def word (f : Frame) (i : Nat) : Region :=
  ⟨f.results.start + i * 8,f.results.start + i * 8 + 8⟩

def active (f : Frame) (ws : List Store) (i : Nat) : Bool :=
  ready f.results ws (word f i)

def finish (f : Frame) (ws : List Store) (b : Bank) :=
  (b 11).toNat == f.words && (b 31).toNat == f.stack.stop &&
  table (b 10).toNat (b 11).toNat == some f.results && ready f.results ws f.results

/-- The child result already occupies the parent's memory. Record the
equivalent write to the parent with those very bytes. -/
def handoff (f : Frame) (ws : List Store) (m : Memory) : Store :=
  ⟨f.results,fun j => memory m ws (f.results.start+j)⟩

def close (x : Loaded) (t : Trail) (f : Frame) (ws : List Store) (b : Bank) : Option Outcome :=
  if fetchAt x.file t.frame.pc = some (.immediate 0x48 0 1 0) ∧ finish f ws (bank t b)
  then tick x.file t.frame (bank t b) else none

variable {x : Loaded} {r : Root} {t : Trail} {bs : List Bank} {b : Bank}
  {f g : Frame} {ws parent : List Store} {top i j : Nat} {out : Outcome}

theorem inBounds (ok : layout f top) : contains f.results (word f i) ↔ i < f.words := by
  have eq := (CodeC10FrameAccess.resultShape ok).2.2.1
  simp [CodeC10Region.contains,word]
  exact ⟨fun h => by have := of_decide_eq_true h; omega,
    fun h => decide_eq_true (by omega)⟩

theorem restore (done : finish f ws b) :
    (b 31).toNat = f.stack.stop ∧ (b 10).toNat = f.results.start ∧
    (b 11).toNat = f.words ∧ ready f.results ws f.results := by
  simp only [finish,Bool.and_eq_true,beq_iff_eq] at done
  exact ⟨done.1.1.2,(CodeC10Region.extent done.1.2).1.symm,done.1.1.1,done.2⟩

theorem initialized (ok : layout f top) :
    ready f.results ws f.results ↔ ∀ i, i < f.words → active f ws i := by
  have self : contains f.results f.results := by simp [contains]
  rw [CodeC10Region.complete self]
  have eq := (CodeC10FrameAccess.resultShape ok).2.2.1
  constructor
  · intro all i live
    have whole := (inBounds ok).mpr live
    exact (CodeC10Region.complete whole).mpr fun j hit => all j (CodeC10FrameAccess.subset whole hit)
  · intro all j hit
    simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at hit
    let i := (j - f.results.start) / 8
    have live : i < f.words := by unfold i; omega
    apply (CodeC10Region.complete ((inBounds ok).mpr live)).mp (all i live) j
    simp [CodeC10Region.inside,word,i]
    exact ⟨decide_eq_true (by omega),decide_eq_true (by omega)⟩

theorem range (ok : layout f top) (done : finish f ws b) :
    (active f ws i ↔ i < f.words) ∧
    (i < f.words → ∀ m n, EqualOn (word f i) (memory m ws) (memory n ws)) := by
  have complete := (initialized ok).mp (restore done).2.2.2
  exact ⟨⟨fun h => (inBounds ok).mp (Bool.and_eq_true_iff.mp h).1,complete i⟩,
    fun live => CodeC10Region.independent (complete i live)⟩

theorem transfer (valid : child g f top parent) (done : finish f ws b)
    (initial m : Memory) :
    ready g.stack (handoff f ws initial :: parent) f.results ∧
    EqualOn f.results (memory m (handoff f ws initial :: parent)) (memory m ws) := by
  have area := (CodeC10FrameAccess.nested valid).2.1
  have fresh := CodeC10Region.independent (restore done).2.2.2 initial m
  refine ⟨CodeC10Region.recorded area _ rfl parent,?_⟩
  intro i hit
  have lower : f.results.start ≤ i := (of_decide_eq_true (Bool.and_eq_true_iff.mp hit).1)
  simp only [memory,handoff,hit,↓reduceIte,Nat.add_sub_of_le lower]
  exact fresh i hit

def Correct (x : Loaded) (t : Trail) (b : Bank) (out : Outcome) : Prop :=
  match t.frame.stack with
  | [] => align x.file (bank t b 1) = sentinel x.file ∧ out = .returned
  | p::ps => align x.file (bank t b 1) = p ∧ out = .go ⟨p,ps⟩ none

theorem checked (entry : r ∈ x.directory) (ran : replay x.file r bs = some t)
    (pass : close x t f ws b = some out) :
    fetchAt x.file t.frame.pc = some (.immediate 0x48 0 1 0) ∧
    finish f ws (bank t b) ∧ Correct x t b out := by
  have hist := (reconstruct x.proof entry ran).1
  unfold close at pass
  split at pass
  · rename_i ok
    refine ⟨ok.1,ok.2,?_⟩
    unfold Correct
    cases stack : t.frame.stack with
    | nil =>
      have hit := ok.1
      simp only [tick,hit,Option.bind_some,CodeC10ControlStep.alignedReturn,
        CodeC10ControlStep.expected,stack,List.headD_nil,↓reduceIte] at pass
      split at pass
      · exact ⟨by assumption,(Option.some.inj pass).symm⟩
      · contradiction
    | cons p ps =>
      rw [CodeC10ByteTrace.inner x.proof entry hist stack ok.1] at pass
      split at pass
      · exact ⟨by assumption,(Option.some.inj pass).symm⟩
      · contradiction
  · contradiction

structure Released (x : Loaded) (t : Trail) (f : Frame) (ws : List Store)
    (b : Bank) (out : Outcome) : Prop where
  control : Correct x t b out
  pointer : (b 31).toNat = f.stack.stop
  start : (b 10).toNat = f.results.start
  length : (b 11).toNat = f.words
  bounds : ∀ i, active f ws i ↔ i < f.words
  bytes : ∀ j, inside f.results j →
    ∃ value, CodeC10Region.last ws j = some value ∧ ∀ m, memory m ws j = value
  prior : ∀ m n, EqualOn f.results (memory m ws) (memory n ws)
  parent : ∀ g parent, child g f top parent → ∀ initial m,
    ready g.stack (handoff f ws initial :: parent) f.results ∧
    EqualOn f.results (memory m (handoff f ws initial :: parent)) (memory m ws)

theorem release (entry : r ∈ x.directory) (ran : replay x.file r bs = some t)
    (shape : layout f top) (pass : close x t f ws b = some out) :
    Released (top := top) x t f ws b out := by
  obtain ⟨_,ok,control⟩ := checked entry ran pass
  obtain ⟨ptr,start,len,init⟩ := restore ok
  exact ⟨control,ptr,start,len,fun _ => (range shape ok).1,
    fun _ hit => CodeC10Region.noStale init hit,CodeC10Region.independent init,
    fun _ _ childOk => transfer childOk ok⟩

def Returns (files : List Loaded) :=
  ∀ x ∈ files, ∀ r ∈ x.directory, ∀ bs t f top ws b out,
    replay x.file r bs = some t → layout f top → close x t f ws b = some out →
    Released (top := top) x t f ws b out

theorem returns (files : List Loaded) : Returns files :=
  fun _ _ _ entry _ _ _ _ _ _ _ ran shape pass => release entry ran shape pass

end SoraSwap.CodeC10FrameReturn
