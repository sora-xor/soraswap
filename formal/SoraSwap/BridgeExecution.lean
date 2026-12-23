/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeComparison
import SoraSwap.CodeC10GuestCalls

/-! From actual unmonitored guest prefixes to an empty principal journal.
Bind only the helper outputs and input memory, at the start of each
comparison sequence. No predicate result or branch choice is an input. -/
namespace SoraSwap.BridgeExecution
open CodeC10Image (File Root text)
open CodeC10BytePC (address)
open CodeC10ByteTrace (Path state)
open CodeC10Guest (Context State run execute step initial setup)
open CodeC10GuestCalls (Invocation)
open BridgePredecessors (interior Pending)
open BridgeOperands (Inputs agrees)
open BridgeComparison (Ready)
open IdSyntax (Profile)
open NoritoChecksum (Bytes)

structure Image (f : File) (bits : Nat) : Prop where
  closed : BridgeControl.check f bits = true
  incoming : BridgePredecessors.check f = true
  zero : CodeC10Literals.numeric f 4 ⟨.integer,0,0⟩

def Supplied (j : Invocation) (p : Profile) (home : Nat) (recipient vault : Bytes) :=
  ∀ k < j.steps, ∀ s, execute j.ctx j.root j.regs j.mem k = some s →
    agrees p j.ctx s (state j.image.file s.trail).pc = true ∧
    Inputs p j.image.file home recipient vault (state j.image.file s.trail).pc s

variable {c : Context} {r : Root} {p : Profile} {bits n : Nat} {bs : Bytes} {j : Invocation}
  {s u : State} {pc : CodeFlow.State} {prior : List Nat}

theorem observed (image : Image c.image.file bits) (root : r ∈ c.image.directory)
    (path : Path c.image.file r s.trail pc prior) (inv : Ready p c.image.file bs s pc.pc) :
    BridgeControl.observed c.image.file s.trail s.regs = true := by
  have valid := image.incoming
  simp only [BridgePredecessors.check,Bool.and_eq_true,decide_eq_true_eq] at valid
  have unique (i : Nat) (hi : i ≤ 1822)
      (hit : s.trail.frame.pc = address c.image.file i) : pc.pc = i := by
    have idx := (CodeC10ByteTrace.lookup c.image.proof root path).1
    rw [hit] at idx
    exact Option.some.inj (idx.symm.trans
      ((CodeC10BytePC.lookup (CodeC10BytePC.fits c.image.proof)).mpr
        ⟨Nat.lt_of_le_of_lt hi valid.1.1,rfl⟩))
  simp only [BridgeControl.observed,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  constructor
  · by_cases hit : s.trail.frame.pc = address c.image.file 1772
    · right
      rw [unique 1772 (by decide) hit] at inv
      have one : s.regs 10 = 1 := inv
      simp [one]
    · exact .inl hit
  · by_cases hit : s.trail.frame.pc = address c.image.file 1822
    · rw [unique 1822 (by decide) hit] at inv
      exact .inr inv
    · exact .inl hit

theorem monitored (image : Image c.image.file bits) (root : r ∈ c.image.directory)
    (path : Path c.image.file r s.trail pc prior)
    (stack : Pending pc) (inv : Ready p c.image.file bs s pc.pc)
    (args : ∀ k < n, ∀ v, run c k s = some v →
      agrees p c v (state c.image.file v.trail).pc = true ∧
      Inputs p c.image.file 0 bs bs (state c.image.file v.trail).pc v)
    (ran : run c n s = some u) : BridgeGuest.audit c n s = some u := by
  induction n generalizing s pc prior with
  | zero => exact ran
  | succ n ih =>
    obtain ⟨v,go,rest⟩ := Option.bind_eq_some_iff.mp ran
    rw [BridgeGuest.audit,ite_eq_left (observed image root path inv),go,Option.bind_some]
    obtain ⟨next,edge,moved⟩ :=
      CodeC10ByteTrace.continues c.image.proof root path (CodeC10Guest.control go)
    have live := ((c.image.proof.all _ root).execution _ (CodeC10TargetFlow.run path.history)).1
    obtain ⟨pending,before⟩ := BridgePredecessors.predecessor image.incoming live stack edge
    apply ih moved pending _ _ rest
    · by_cases mid : interior next.pc = true
      · obtain ⟨eq,word⟩ := before mid
        have source := args 0 (Nat.zero_lt_succ _) s rfl
        rw [(CodeC10ByteTrace.unique c.image.proof root path).1] at source
        rw [eq] at mid ⊢
        exact BridgeComparison.advance image.zero source.1 source.2 inv mid
          (by rw [path.frame,CodeC10ControlStep.fetched c.image.proof live,word]) go
      · exact BridgeComparison.outside (by simpa using mid)
    · intro k lt w prefixRun
      exact args (k+1) (Nat.succ_lt_succ lt) w (Option.bind_eq_some_iff.mpr ⟨v,go,prefixRun⟩)

theorem enter (image : Image j.image.file bits) (root : j.root ∈ j.image.directory)
    (entry : j.root.address / 4 = 1616)
    (args : Supplied j p 0 bs bs)
    (ran : execute j.ctx j.root j.regs j.mem j.steps = some u) :
    BridgeGuest.enter j.ctx j.root j.regs j.mem j.steps = some u := by
  obtain ⟨d,start,runOK⟩ := Option.bind_eq_some_iff.mp ran
  refine Option.bind_eq_some_iff.mpr ⟨d,start,monitored (p := p) (bs := bs) image root
    (CodeC10ByteTrace.start j.image.proof root) (by simp [Pending]) ?_ ?_ runOK⟩
  · apply BridgeComparison.outside
    change interior (j.root.address / 4) = false
    rw [entry]
    decide
  · exact fun k lt v pre => args k lt v (Option.bind_eq_some_iff.mpr ⟨d,start,pre⟩)

def Silent (j : Invocation) :=
  (∀ k ≤ j.steps, ∃ v, execute j.ctx j.root j.regs j.mem k = some v ∧ BridgeGuest.Quiet j.ctx v) ∧
  j.calls = some []

theorem silent {out} (image : Image j.image.file bits) (root : j.root ∈ j.image.directory)
    (entry : j.root.address / 4 = 1616)
    (args : Supplied j p 0 bs bs) (done : j.done = some out) : Silent j := by
  obtain ⟨vs,calls⟩ := CodeC10GuestCalls.complete done
  simp only [Invocation.done,CodeC10Guest.result,bind,Option.bind_eq_some_iff] at done
  obtain ⟨d,init,u,ran,_⟩ := done
  have pass := enter image root entry args (Option.bind_eq_some_iff.mpr ⟨d,init,ran⟩)
  have clean := (BridgeGuest.allSteps image.closed root entry pass).2
  refine ⟨clean,?_⟩
  cases vs with
  | nil => exact calls
  | cons v vs =>
    obtain ⟨relevant,i,lt,s,key,ex,hit,rfl⟩ :=
      (CodeC10GuestCalls.enumerates calls).mp List.mem_cons_self
    obtain ⟨w,pre,quiet⟩ := clean i (Nat.le_of_lt lt)
    cases Option.some.inj (ex.symm.trans pre)
    have excluded := quiet key hit
    simp only [CodeC10GuestCalls.relevant,CodeC10GuestHistory.entry,CodeC10Image.subjects,
      List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at relevant
    grind

end SoraSwap.BridgeExecution
