/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ControlStep
import SoraSwap.CodeC10TargetFlow

/-! Replay prefixes from entry, retaining reverse byte PCs and the protected
stack. A call overrides x1 at the next boundary. Returning does not restore
x1, so a later return must pass the link check again. -/
namespace SoraSwap.CodeC10ByteTrace
open CodeC10BytePC (Word base address sentinel index align fits)
open CodeC10ControlStep (Bank Frame Outcome vote execute fetchAt expected tick Models lift)
open CodeC10Image (File Root Certified raw text)
open CodeC10TargetFlow (History run)
open CodeC10Control (instruction)
open CodeFlow (State within need)

structure Trail where
  frame : Frame
  prior : List Word
  link : Option Word
  deriving DecidableEq, Repr

def beginAt (f : File) (r : Root) : Trail :=
  ⟨⟨BitVec.ofNat 64 (base f + r.address),[]⟩,[],some (sentinel f)⟩

def bank (t : Trail) (b : Bank) : Bank :=
  fun i => if i = 1 then t.link.getD (b i) else b i

def extend (t : Trail) : Option Outcome → Option Trail
  | some (.go frame link) => some ⟨frame,t.frame.pc::t.prior,link⟩
  | _ => none

def replayFrom (f : File) : Trail → List Bank → Option Trail
  | t,[] => some t
  | t,b::bs => (extend t (tick f t.frame (bank t b))).bind fun next => replayFrom f next bs

def replay (f : File) (r : Root) := replayFrom f (beginAt f r)

structure Path (f : File) (r : Root) (t : Trail) (s : State) (prior : List Nat) : Prop where
  history : History (text f) (r.address / 4) s prior
  frame : t.frame = lift f s
  visits : t.prior = prior.map (address f)
  pending : ∀ v, t.link = some v → v = expected f t.frame

variable {f : File} {rs : List Root} {r : Root} {s : State} {prior : List Nat}
  {t u : Trail} {b : Bank} {bs : List Bank} {result : Outcome} {id : Nat}

theorem start (ok : Certified f rs) (root : r ∈ rs) :
    Path f r (beginAt f r) ⟨r.address / 4,[]⟩ [] := by
  refine ⟨.initial,?_,rfl,fun v h => (Option.some.inj h).symm⟩
  have aligned := (ok.all r root).aligned
  simp only [beginAt,lift,address,List.map_nil]
  rw [show r.address / 4 * 4 = r.address by omega]

theorem step (ok : Certified f rs) (root : r ∈ rs) (path : Path f r t s prior)
    (pass : tick f t.frame (bank t b) = some result) : Models f s result := by
  obtain ⟨live,saved,_⟩ := (ok.all _ root).execution _ (run path.history)
  rw [path.frame] at pass
  exact CodeC10ControlStep.refines ok live saved pass

theorem continues (ok : Certified f rs) (root : r ∈ rs) (path : Path f r t s prior)
    (go : extend t (tick f t.frame (bank t b)) = some u) :
    ∃ next, CodeC10Flow.Step (text f) s next ∧ Path f r u next (s.pc::prior) := by
  cases resultEq : tick f t.frame (bank t b) with
  | none => rw [resultEq] at go; contradiction
  | some result =>
    rw [resultEq] at go
    cases result with
    | returned | aborted => contradiction
    | go dest link =>
      obtain ⟨next,edge,rfl,rfl⟩ := step ok root path resultEq
      have eq := Option.some.inj go
      subst u
      refine ⟨next,edge,.more path.history edge,rfl,?_,?_⟩
      · simp only [path.frame,path.visits,lift,List.map_cons]
      · intro v h
        simp only at h
        cases edge with
        | enter hit =>
          rw [hit] at h
          exact (Option.some.inj h).symm
        | leave hit => rw [hit] at h; contradiction
        | ordinary no _ =>
          cases e : instruction (text f) _ with
          | call d => exact False.elim (no d e)
          | _ => rw [e] at h; contradiction

theorem follow (ok : Certified f rs) (root : r ∈ rs) (path : Path f r t s prior)
    (pass : replayFrom f t bs = some u) :
    ∃ next ps, Path f r u next ps ∧ ps.length = bs.length + prior.length := by
  induction bs generalizing t s prior with
  | nil =>
    have eq := Option.some.inj pass
    subst u
    exact ⟨s,prior,path,by simp⟩
  | cons b bs ih =>
    rw [replayFrom] at pass
    obtain ⟨v,go,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨next,_,p⟩ := continues ok root path go
    obtain ⟨last,ps,h,len⟩ := ih p more
    exact ⟨last,ps,h,by simp only [List.length_cons] at *; omega⟩

theorem history (ok : Certified f rs) (root : r ∈ rs)
    (pass : replay f r bs = some t) : ∃ s prior, Path f r t s prior ∧ prior.length = bs.length := by
  exact follow ok root (start ok root) pass

theorem previousLive (ok : Certified f rs) (root : r ∈ rs)
    (h : History (text f) (r.address / 4) s prior) :
    ∀ j ∈ prior, j < (text f).size := by
  induction h with
  | initial => simp
  | more prev _ ih =>
    intro j mem
    rcases List.mem_cons.mp mem with eq|earlier
    · subst j; exact ((ok.all _ root).execution _ (run prev)).1
    · exact ih j earlier

theorem lookup (ok : Certified f rs) (root : r ∈ rs) (path : Path f r t s prior) :
    index f t.frame.pc = some s.pc ∧ t.frame.pc ≠ sentinel f ∧
    (∀ w ∈ t.frame.stack, w ≠ sentinel f ∧ ∃ j, index f w = some j) ∧
    (∀ w ∈ t.prior, ∃ i, index f w = some i) := by
  obtain ⟨live,saved,_⟩ := (ok.all _ root).execution _ (run path.history)
  have ready := fits ok
  rw [path.frame,path.visits]
  refine ⟨(CodeC10BytePC.lookup ready).mpr ⟨live,rfl⟩,CodeC10BytePC.below ready live,?_,?_⟩
  · intro w mem
    obtain ⟨j,h,rfl⟩ := List.mem_map.mp mem
    exact ⟨CodeC10BytePC.below ready (saved _ h),j,(CodeC10BytePC.lookup ready).mpr ⟨saved _ h,rfl⟩⟩
  · intro w mem
    obtain ⟨j,h,rfl⟩ := List.mem_map.mp mem
    exact ⟨j,(CodeC10BytePC.lookup ready).mpr ⟨previousLive ok root path.history j h,rfl⟩⟩

theorem host (ok : Certified f rs) (root : r ∈ rs) (path : Path f r t s prior)
    (seen : fetchAt f t.frame.pc = some (.syscall id)) :
    CodeC10Word.decode (raw f s.pc) = some (.syscall id) ∧
    instruction (text f) s.pc = .host id ∧ within (need id) r.mask ∧
    id ∈ CodeFlow.services ∧ id ∉ CodeDispatch.excluded ∧ raw f s.pc = 0x60000000 + id := by
  obtain ⟨live,_,cap⟩ := (ok.all _ root).execution _ (run path.history)
  rw [path.frame,CodeC10ControlStep.fetched ok live] at seen
  have word : instruction (text f) s.pc = .host id := by
    apply CodeC10Control.syscalls.mpr
    rw [CodeImage.fetch_eq]
    exact seen
  exact ⟨seen,word,cap id word,CodeC10Image.restricted ok live seen⟩

theorem outer (ok : Certified f rs) (root : r ∈ rs) (path : Path f r t s prior) :
    tick f t.frame (bank t b) = some .returned ↔
      fetchAt f t.frame.pc = some (.immediate 0x48 0 1 0) ∧ t.frame.stack = [] ∧
      align f (bank t b 1) = sentinel f := by
  constructor
  · intro pass
    obtain ⟨ret,empty⟩ := step ok root path pass
    have live := ((ok.all _ root).execution _ (run path.history)).1
    have fetched : fetchAt f t.frame.pc = some (.immediate 0x48 0 1 0) := by
      rw [path.frame,CodeC10ControlStep.fetched ok live,raw,← CodeImage.fetch_eq]
      exact CodeC10Control.ordinaryReturn.mp ret
    have stack : t.frame.stack = [] := by simp [path.frame,lift,empty]
    refine ⟨fetched,stack,?_⟩
    simp only [tick,fetched,Option.bind_some,CodeC10ControlStep.alignedReturn,expected,
      stack,List.headD_nil,↓reduceIte] at pass
    split at pass <;> first | assumption | contradiction
  · rintro ⟨fetched,empty,same⟩
    simp only [tick,fetched,Option.bind_some,CodeC10ControlStep.alignedReturn,expected,
      empty,List.headD_nil,same,↓reduceIte]

theorem inner {top : Word} {tail : List Word} (ok : Certified f rs) (root : r ∈ rs)
    (path : Path f r t s prior) (stack : t.frame.stack = top::tail)
    (ret : fetchAt f t.frame.pc = some (.immediate 0x48 0 1 0)) :
    tick f t.frame (bank t b) =
      if align f (bank t b 1) = top then some (.go ⟨top,tail⟩ none) else none := by
  have bound := ((lookup ok root path).2.2.1 top (stack.symm ▸ List.mem_cons_self)).1
  simp only [tick,ret,Option.bind_some,CodeC10ControlStep.alignedReturn,expected,stack,
    List.headD_cons,List.tail_cons,bound,↓reduceIte]
  split <;> simp_all

def position (f : File) (pc : Word) := (pc.toNat - base f) / 4

def state (f : File) (t : Trail) : State :=
  ⟨position f t.frame.pc,t.frame.stack.map (position f)⟩

def previous (f : File) (t : Trail) := t.prior.map (position f)

theorem unique (ok : Certified f rs) (root : r ∈ rs) (path : Path f r t s prior) :
    state f t = s ∧ previous f t = prior := by
  have recover (i : Nat) (bound : i < (text f).size) : position f (address f i) = i := by
    rw [position,(CodeC10BytePC.exactPC (fits ok) (Nat.le_of_lt bound)).1]
    omega
  have undo (xs : List Nat) (bounded : ∀ i ∈ xs, i < (text f).size) :
      (xs.map (address f)).map (position f) = xs := by
    rw [List.map_map]
    calc
      _ = xs.map id := List.map_congr_left (fun i mem => recover i (bounded i mem))
      _ = xs := List.map_id _
  obtain ⟨live,saved,_⟩ := (ok.all r root).execution _ (run path.history)
  simp only [state,previous,path.frame,path.visits,lift,recover _ live,undo _ saved,
    undo _ (previousLive ok root path.history),and_self]

theorem reconstruct (ok : Certified f rs) (root : r ∈ rs) (pass : replay f r bs = some t) :
    Path f r t (state f t) (previous f t) ∧ (previous f t).length = bs.length := by
  obtain ⟨s,ps,h,len⟩ := history ok root pass
  obtain ⟨eq,eq'⟩ := unique ok root h
  rw [eq,eq']
  exact ⟨h,len⟩

end SoraSwap.CodeC10ByteTrace
