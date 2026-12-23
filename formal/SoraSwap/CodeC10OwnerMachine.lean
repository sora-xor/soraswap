/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10OwnerPort
import SoraSwap.CodeC10OwnerBatch
import SoraSwap.CodeC10FrameMachine

/-! Execute the strict guest with an ordinary memory map. The raw host
only gets a restricted read port. Check every store before exposing the
next state. The cursor and ordinary permission checks may reject a step
the frame interpreter alone would accept. -/
namespace SoraSwap.CodeC10OwnerMachine
open CodeC10Guest (Context State current initial setup advance action commit top release)
open CodeC10OwnerMap (Map Valid)
open CodeC10OwnerPort (Limited guarded respond admitted)
open CodeC10OwnerCursor (capacity)
open CodeC10OwnerBatch (check Safe)
open CodeC10Region (Memory Store Region)
open CodeC10FrameAccess (Frame)
open CodeC10ControlStep (Bank)
open CodeC10Image (Root)
open CodeC10ByteTrace (Trail)
open CodeC10GuestISA (Action Reply)

structure Limits where
  heap : Nat
  allocated : Nat
  deriving DecidableEq, Repr

def layout (cfg : Limits) (g : Context) : Map :=
  ⟨g.image.file.size - 48,cfg.heap,top g.gas⟩

def owned (cfg : Limits) (r : Region) :=
  0x100000 ≤ r.start ∧ r.start ≤ r.stop ∧ r.stop ≤ 0x100000 + cfg.allocated

def Ready (cfg : Limits) (g : Context) (d : Frame) :=
  48 ≤ g.image.file.size ∧ Valid (layout cfg g) ∧ cfg.allocated ≤ cfg.heap ∧
  (d.args = ⟨0,0⟩ ∨ owned cfg d.args) ∧ owned cfg d.results

instance (cfg : Limits) (g : Context) (d : Frame) : Decidable (Ready cfg g d) := by
  unfold Ready owned
  infer_instance

structure Stage where
  guest : State
  cursor : Nat

def step (x : Map) (g : Context) (s : Stage) : Option Stage := do
  let t ← advance g s.guest
  let a ← action g s.guest
  let res ← respond x g s.guest a
  let k ← check x s.cursor res.stores
  let u ← commit g s.guest t a res
  return ⟨u,k⟩

def run (x : Map) (g : Context) : Nat → Stage → Option Stage
  | 0,s => some s
  | n+1,s => (step x g s).bind (run x g n)

/-- Heap allocation is a supplied opening. The ordinary heap limit
remains fixed in this invocation. The output cursor starts at zero. -/
def execute (cfg : Limits) (g : Context) (r : Root) (b : Bank) (m : Memory) (n : Nat) := do
  let d ← setup g r b
  guard (Ready cfg g d)
  run (layout cfg g) g n ⟨initial g r b m d,0⟩

def result (cfg : Limits) (g : Context) (r : Root) (b : Bank) (m : Memory) (n : Nat) := do
  let d ← setup g r b
  let s ← execute cfg g r b m n
  release g d s.guest

variable {x : Map} {g : Context} {r : Root} {b : Bank} {m : Memory} {d : Frame}
  {s u : Stage} {n i : Nat} {cfg : Limits} {w : Store}

theorem Ready.separate (ready : Ready cfg g d) : CodeC10FrameLedger.separate d := by
  have limit : cfg.heap ≤ 0x100000 := ready.2.1.heap
  obtain ⟨_,_,allocated,zero|args,results⟩ := ready
  · simp only [zero,CodeC10FrameLedger.separate,CodeC10FrameAccess.floor,owned] at *
    omega
  · unfold CodeC10FrameLedger.separate CodeC10FrameAccess.floor
    unfold owned at args results
    omega

theorem checked (go : step x g s = some u) :
    ∃ t a res, advance g s.guest = some t ∧ action g s.guest = some a ∧
      respond x g s.guest a = some res ∧ check x s.cursor res.stores = some u.cursor ∧
      commit g s.guest t a res = some u.guest := by
  simp only [step,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at go
  obtain ⟨t,dest,a,inst,res,answer,k,move,v,pass,rfl⟩ := go
  exact ⟨t,a,res,dest,inst,answer,move,pass⟩

theorem state (go : step x g s = some u) :
    CodeC10Guest.step (guarded x g) s.guest = some u.guest := by
  obtain ⟨t,a,res,dest,inst,answer,_,done⟩ := checked go
  rw [CodeC10OwnerPort.response] at answer
  split at answer
  · simp only [CodeC10Guest.step,bind,Option.bind_eq_some_iff]
    exact ⟨t,dest,a,inst,res,answer,done⟩
  · contradiction

theorem safe (ok : Valid x) (small : s.cursor ≤ capacity) (go : step x g s = some u) :
    Safe x s.cursor u.cursor s.guest.space.mem u.guest.space.mem := by
  obtain ⟨_,_,_,_,_,_,moved,done⟩ := checked go
  exact CodeC10OwnerBatch.committed ok small moved done

theorem states (go : run x g n s = some u) :
    CodeC10Guest.run (guarded x g) n s.guest = some u.guest := by
  induction n generalizing s with
  | zero => cases Option.some.inj go; rfl
  | succ n ih =>
    obtain ⟨v,start,rest⟩ := Option.bind_eq_some_iff.mp go
    exact Option.bind_eq_some_iff.mpr ⟨_,state start,ih rest⟩

theorem preserved (ok : Valid x) (small : s.cursor ≤ capacity) (go : run x g n s = some u) :
    Safe x s.cursor u.cursor s.guest.space.mem u.guest.space.mem := by
  induction n generalizing s with
  | zero => cases Option.some.inj go; exact .refl _ _ _ small
  | succ n ih =>
    obtain ⟨v,start,rest⟩ := Option.bind_eq_some_iff.mp go
    have h := safe ok small start
    exact h.trans (ih h.bounded rest)

theorem append (x : Map) (g : Context) (n k : Nat) (s : Stage) :
    run x g (n+k) s = (run x g n s).bind (run x g k) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add,run,run]
    cases step x g s with
    | none => rfl
    | some v => exact ih v

theorem started (go : execute cfg g r b m n = some u) :
    ∃ d, setup g r b = some d ∧ Ready cfg g d ∧
      run (layout cfg g) g n ⟨initial g r b m d,0⟩ = some u := by
  simp only [execute,bind,Option.bind_eq_some_iff] at go
  obtain ⟨f,init,_,h,ran⟩ := go
  exact ⟨f,init,by simpa [guard] using h,ran⟩

theorem before (go : execute cfg g r b m n = some u) (lt : i ≤ n) :
    ∃ s, execute cfg g r b m i = some s ∧ run (layout cfg g) g (n-i) s = some u := by
  obtain ⟨f,init,ready,ran⟩ := started go
  rw [← Nat.add_sub_of_le lt,append] at ran
  obtain ⟨v,h,tail⟩ := Option.bind_eq_some_iff.mp ran
  exact ⟨v,by simp [execute,init,ready,guard,h],tail⟩

theorem progress (go : execute cfg g r b m n = some u) :
    Safe (layout cfg g) 0 u.cursor m u.guest.space.mem := by
  obtain ⟨_,_,ready,ran⟩ := started go
  exact preserved ready.2.1 (Nat.zero_le _) ran

theorem interval (go : execute cfg g r b m n = some u)
    (earlier : execute cfg g r b m i = some s) (lt : i ≤ n) :
    Safe (layout cfg g) s.cursor u.cursor s.guest.space.mem u.guest.space.mem := by
  obtain ⟨v,ran,rest⟩ := before go lt
  cases Option.some.inj (ran.symm.trans earlier)
  obtain ⟨_,_,ready,_⟩ := started go
  exact preserved ready.2.1 (progress ran).bounded rest

theorem simulated (go : execute cfg g r b m n = some u) :
    CodeC10Guest.execute (guarded (layout cfg g) g) r b m n = some u.guest := by
  obtain ⟨d,init,_,ran⟩ := started go
  exact Option.bind_eq_some_iff.mpr ⟨d,init,states ran⟩

theorem restrict (ok : Limited x g) : guarded x g = g := by
  have eq : (guarded x g).host = g.host := by
    funext n id bank port
    exact ok n id bank port
  exact congrArg (fun h => (⟨g.image,g.gas,h⟩ : Context)) eq

theorem executed (ok : Limited (layout cfg g) g) (go : execute cfg g r b m n = some u) :
    CodeC10Guest.execute g r b m n = some u.guest := by
  have h := simulated go
  rwa [restrict ok] at h

theorem rebuilt (ok : Limited (layout cfg g) g) (go : execute cfg g r b m n = some u)
    (init : setup g r b = some d) :
    CodeC10FrameMachine.execute g r b m n = some (CodeC10FrameMachine.project d u.guest) := by
  obtain ⟨_,found,ready,_⟩ := started go
  cases Option.some.inj (found.symm.trans init)
  rw [CodeC10FrameMachine.executed found ready.separate,executed ok go,Option.map_some]

theorem returned (ok : Limited (layout cfg g) g) (go : result cfg g r b m n = some w) :
    CodeC10Guest.result g r b m n = some w := by
  simp only [result,bind,Option.bind_eq_some_iff] at go
  obtain ⟨d,init,v,ran,close⟩ := go
  have h := executed ok ran
  rw [CodeC10Guest.execute,init,Option.bind_some] at h
  simp only [CodeC10Guest.result,bind,init,Option.bind_some,h,close]

/-- Every executed instruction, including every host call before the
last one, supplies a checked store list and a valid next state. -/
theorem atStep (go : execute cfg g r b m n = some u) (lt : i < n) :
    ∃ s v, execute cfg g r b m i = some s ∧ execute cfg g r b m (i+1) = some v ∧
      step (layout cfg g) g s = some v := by
  obtain ⟨v,ran,_⟩ := before go lt
  obtain ⟨s,earliest,tail⟩ := before ran (Nat.le_succ i)
  rw [show i.succ - i = 1 by omega] at tail
  exact ⟨s,v,earliest,ran,by simpa [run] using tail⟩

end SoraSwap.CodeC10OwnerMachine
