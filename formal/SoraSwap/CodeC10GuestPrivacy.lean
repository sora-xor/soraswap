/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Guest

/-! Noninterference for arbitrary prior contents of the fresh stack and
the reserved result table. Equal host functions can depend on the
observations below, including all bytes admitted by the read port.
The private raw memory function itself is never an observation. -/
namespace SoraSwap.CodeC10GuestPrivacy
open CodeC10Guest (State Context current action reply advance adjust commit step run
  execute release result initial setup)
open CodeC10ByteTrace (Trail)
open CodeC10ControlStep (Bank)
open CodeC10MemoryPort (Space Mirrors single fetch chain writes views loads)
open CodeC10FrameAccess (Frame floor)
open CodeC10MemoryView (fresh first output packet Slot)
open CodeC10Region (Memory Store EqualOn inside)
open CodeC10GuestISA (Action Reply)

structure Same (s u : State) : Prop where
  trail : s.trail = u.trail
  regs : s.regs = u.regs
  space : CodeC10MemoryPort.Same s.space u.space
  ordinal : s.ordinal = u.ordinal

def Fresh (d : Frame) (m l : Memory) :=
  (∀ i, i < floor → ¬inside d.results i → m i = l i) ∧ EqualOn d.args m l

variable {c : Context} {s u : State} {p q : Space} {t : Trail} {a : Action}
  {b : Bank} {d : Frame} {r : CodeC10Image.Root} {n : Nat} {m l : Memory}

theorem symm (eq : Same s u) : Same u s := by
  exact ⟨eq.trail.symm,eq.regs.symm,CodeC10MemoryPort.symm eq.space,eq.ordinal.symm⟩

theorem start (h : Fresh d m l) :
    Same (initial c r b m d) (initial c r b l d) := by
  exact ⟨rfl,rfl,⟨rfl,first h.1 h.2⟩,rfl⟩

theorem adjusted (eq : CodeC10MemoryPort.Same p q) :
    Mirrors CodeC10MemoryPort.Same (adjust c t a b p) (adjust c t a b q) := by
  unfold adjust
  cases t.link with
  | none =>
    cases a with
    | leave => exact CodeC10MemoryPort.leave eq b
    | _ => exact fun _ e => ⟨q,rfl,by cases Option.some.inj e; exact eq⟩
  | some _ =>
    intro x pass
    simp only [bind,Option.bind_eq_some_iff] at pass
    obtain ⟨i,idx,f,found,done⟩ := pass
    obtain ⟨y,entered,rel⟩ := CodeC10MemoryPort.enter eq f (CodeC10Guest.top c.gas) x done
    exact ⟨y,Option.bind_eq_some_iff.mpr ⟨i,idx,Option.bind_eq_some_iff.mpr ⟨f,found,entered⟩⟩,rel⟩

theorem bank (eq : Same s u) : current s = current u := by
  rw [current,current,eq.trail,eq.regs]

theorem committed (eq : Same s u) (res : Reply) :
    Mirrors Same (commit c s t a res) (commit c u t a res) := by
  unfold commit
  rw [bank eq,eq.ordinal]
  apply chain (CodeC10MemoryPort.batch eq.space res.stores)
  intro p q rel
  apply chain (adjusted rel)
  intro x y same v seen
  cases Option.some.inj seen
  exact ⟨_,rfl,⟨rfl,rfl,same,rfl⟩⟩

theorem responses (eq : Same s u) : reply c s = reply c u := by
  rw [reply,reply,bank eq,loads eq.space,eq.ordinal,views eq.space]

theorem advances (eq : Same s u) : advance c s = advance c u := by
  rw [advance,advance,eq.trail,bank eq]

theorem actions (eq : Same s u) : action c s = action c u := by
  rw [action,action,eq.trail]

theorem lockstep (eq : Same s u) : Mirrors Same (step c s) (step c u) := by
  unfold step
  rw [advances eq,actions eq,responses eq]
  intro x pass
  simp only [bind,Option.bind_eq_some_iff] at pass ⊢
  obtain ⟨t,h,a,f,res,g,done⟩ := pass
  obtain ⟨y,seen,same⟩ := committed eq res x done
  exact ⟨y,⟨t,h,a,f,res,g,seen⟩,same⟩

theorem follows (eq : Same s u) : Mirrors Same (run c n s) (run c n u) := by
  induction n generalizing s u with
  | zero =>
    intro x pass
    cases Option.some.inj pass
    exact ⟨_,rfl,eq⟩
  | succ _ ih =>
    rw [run,run]
    exact chain (lockstep eq) (fun _ _ rel => ih rel)

theorem returning (eq : Same s u) : release c d s = release c d u := by
  have fs := eq.space.frames
  have agree := eq.space.memory
  unfold release
  rw [← fs,← eq.regs,← eq.trail]
  cases parts : s.space.frames with
  | nil => rfl
  | cons slot rest =>
    cases rest with
    | cons _ _ => rfl
    | nil =>
      simp only
      split
      · rename_i ok
        obtain ⟨rfl,pass⟩ := ok
        rw [CodeC10FrameReturn.close] at pass
        split at pass <;> try contradiction
        rename_i h
        rw [parts] at agree
        exact congrArg some (packet (output agree h.2))
      · rfl

/-- The entire usable interface at a prefix, including the next service
response (if requested), protected return check and released bytes. -/
structure Observation where
  trail : Trail
  regs : Bank
  ordinal : Nat
  port : CodeC10MemoryPort.ReadPort
  next : Option Trail
  effect : Option Action
  response : Option Reply
  result : Option Store

def observe (c : Context) (d : Frame) (s : State) : Observation :=
  ⟨s.trail,current s,s.ordinal,single s.space,advance c s,action c s,
    (advance c s).bind fun _ => (action c s).bind (reply c s),release c d s⟩

theorem equal (eq : Same s u) : observe c d s = observe c d u := by
  unfold observe
  rw [eq.trail,bank eq,eq.ordinal,views eq.space,advances eq,actions eq,responses eq,returning eq]

theorem project {α β : Type} {R : α → α → Prop} {x y : Option α} {obs : α → β}
    (forward : Mirrors R x y) (backward : Mirrors R y x)
    (respect : ∀ a b, R a b → obs a = obs b) : x.map obs = y.map obs := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b => obtain ⟨_,h,_⟩ := backward b rfl; contradiction
  | some a =>
    obtain ⟨b,h,same⟩ := forward a rfl
    rw [h,Option.map_some,Option.map_some,respect _ _ same]

theorem prefixes (eq : Same s u) :
    (run c n s).map (observe c d) = (run c n u).map (observe c d) := by
  exact project (follows eq) (follows (symm eq)) (fun _ _ h => equal h)

theorem hidden (ok : setup c r b = some d) (h : Fresh d m l) (n : Nat) :
    (execute c r b m n).map (observe c d) = (execute c r b l n).map (observe c d) := by
  rw [execute,execute,ok,Option.bind_some,Option.bind_some]
  exact prefixes (start h)

theorem rejected (ok : setup c r b = some d) (h : Fresh d m l) (n : Nat) :
    execute c r b m n = none ↔ execute c r b l n = none := by
  simpa only [Option.map_eq_none_iff] using
    (congrArg (· = none) (hidden ok h n)).to_iff

theorem returned (ok : setup c r b = some d) (h : Fresh d m l) (n : Nat) :
    result c r b m n = result c r b l n := by
  have same := congrArg (fun x => x.bind Observation.result) (hidden ok h n)
  simp only [result,execute,ok,Option.bind_some,Option.bind_map] at same ⊢
  exact same

end SoraSwap.CodeC10GuestPrivacy
