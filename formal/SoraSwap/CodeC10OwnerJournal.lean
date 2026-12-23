/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10OwnerIsolation
import SoraSwap.CodeC10FrameCalls

/-! Only a completed ordinary and frame checked run can emit a journal.
Every retained operation and dispatch comes from the live checked step. -/
namespace SoraSwap.CodeC10OwnerJournal
open CodeC10Guest (Context initial setup)
open CodeC10GuestCalls (Invocation relevant)
open CodeC10GuestHistory (Occurrence service entry prepend)
open CodeC10OwnerMachine (Limits Stage step run execute result layout)
open CodeC10OwnerMap (Map Valid)
open CodeC10OwnerPort (Limited)
open CodeC10OwnerIsolation (Fresh Same)
open CodeC10Region (Store Memory)
open CodeC10FrameAccess (Frame)

def scan (x : Map) (g : Context) : Nat → Nat → Stage → Option (List Occurrence)
  | 0,_,_ => some []
  | n+1,i,s => do
    let u ← step x g s
    let tail ← scan x g n (i+1) u
    return prepend (service g s.guest) i s.guest tail

def done (cfg : Limits) (j : Invocation) := result cfg j.ctx j.root j.regs j.mem j.steps

def calls (cfg : Limits) (j : Invocation) : Option (List Occurrence) := do
  let _ ← done cfg j
  let d ← setup j.ctx j.root j.regs
  let vs ← scan (layout cfg j.ctx) j.ctx j.steps 0 ⟨initial j.ctx j.root j.regs j.mem d,0⟩
  return vs.filter relevant

variable {cfg : Limits} {j : Invocation} {x : Map} {g : Context} {n i : Nat}
  {s u : Stage} {w : Store} {l : Memory} {d : Frame} {vs : List Occurrence} {v : Occurrence}

theorem scanned (limited : Limited x g) (go : run x g n s = some u) (i : Nat) :
    scan x g n i s = CodeC10GuestHistory.scan g n i s.guest := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨p,first,tail⟩ := Option.bind_eq_some_iff.mp go
    have ran := CodeC10OwnerMachine.state first
    rw [CodeC10OwnerMachine.restrict limited] at ran
    rw [scan,CodeC10GuestHistory.scan,first,ran]
    simp only [bind,Option.bind_some,ih tail]

theorem called (limited : Limited (layout cfg j.ctx) j.ctx) (paid : done cfg j = some w) :
    calls cfg j = j.calls := by
  have returned := CodeC10OwnerMachine.returned limited paid
  have pass := paid
  simp only [done,result,bind,Option.bind_eq_some_iff] at pass
  obtain ⟨f,init,u,exec,_⟩ := pass
  obtain ⟨_,other,_,ran⟩ := CodeC10OwnerMachine.started exec
  cases Option.some.inj (other.symm.trans init)
  simp only [calls,Invocation.calls,Invocation.done,Invocation.history,CodeC10GuestHistory.collect,
    paid,returned,other,bind,Option.bind_some,scanned limited ran]

theorem parallel (ok : Valid x) (eq : Same x s u) (n i : Nat) :
    scan x g n i s = scan x g n i u := by
  induction n generalizing s u i with
  | zero => rfl
  | succ n ih =>
    have inst : service g s.guest = service g u.guest := by
      rw [service,service,CodeC10Guest.action,CodeC10Guest.action,eq.1.trail]
    have add : ∀ head tail, prepend head i s.guest tail = prepend head i u.guest tail := by
      intro head tail
      cases head with
      | none => rfl
      | some => simp only [prepend,entry,eq.1.trail,eq.1.ordinal,CodeC10OwnerIsolation.bank eq.1]
    rw [scan,scan,inst]
    cases first : step x g s with
    | none =>
      cases other : step x g u with
      | none => rfl
      | some v =>
        obtain ⟨_,h,_⟩ := CodeC10OwnerIsolation.lockstep ok eq.symm v other
        rw [first] at h
        contradiction
    | some v =>
      obtain ⟨_,other,same⟩ := CodeC10OwnerIsolation.lockstep ok eq v first
      rw [other]
      simp only [bind,Option.bind_some,add,ih same]

theorem isolated (init : setup j.ctx j.root j.regs = some d)
    (h : Fresh (layout cfg j.ctx) d j.mem l) :
    calls cfg j = calls cfg {j with mem := l} := by
  simp only [calls,done,CodeC10OwnerIsolation.result_eq init h,init,bind,Option.bind_some]
  cases go : result cfg j.ctx j.root j.regs l j.steps with
  | none => rfl
  | some w =>
    obtain ⟨_,other,tail⟩ := Option.bind_eq_some_iff.mp go
    obtain ⟨_,ran,_⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_,found,ready,_⟩ := CodeC10OwnerMachine.started ran
    cases Option.some.inj (found.symm.trans init)
    have same : Same (layout cfg j.ctx)
        ⟨initial j.ctx j.root j.regs j.mem d,0⟩ ⟨initial j.ctx j.root j.regs l d,0⟩ :=
      ⟨CodeC10OwnerIsolation.start found ready h,rfl⟩
    rw [parallel ready.2.1 same]

/-- Link a recorded visit to both sides of the instruction and to
its ordered output cursor transition. -/
def At (cfg : Limits) (j : Invocation) (v : Occurrence) :=
  CodeC10FrameCalls.At j v ∧ ∃ s u,
    execute cfg j.ctx j.root j.regs j.mem v.cut = some s ∧
    execute cfg j.ctx j.root j.regs j.mem (v.cut+1) = some u ∧
    v = entry v.cut s.guest v.id ∧
    step (layout cfg j.ctx) j.ctx s = some u ∧
    CodeC10OwnerBatch.Safe (layout cfg j.ctx) s.cursor u.cursor
      s.guest.space.mem u.guest.space.mem

theorem visited (limited : Limited (layout cfg j.ctx) j.ctx)
    (paid : done cfg j = some w) (journal : j.calls = some vs) (mem : v ∈ vs) :
    At cfg j v := by
  simp only [done,result,bind,Option.bind_eq_some_iff] at paid
  obtain ⟨_,_,_,go,_⟩ := paid
  obtain ⟨f,init,ready,_⟩ := CodeC10OwnerMachine.started go
  refine ⟨CodeC10FrameCalls.visited ⟨f,init,ready.separate⟩ journal mem,?_⟩
  obtain ⟨_,cut,lt,state,id,ran,_,rfl⟩ := (CodeC10GuestCalls.enumerates journal).mp mem
  obtain ⟨s,u,beginAt,endAt,move⟩ := CodeC10OwnerMachine.atStep go lt
  have agree := Option.some.inj ((CodeC10OwnerMachine.executed limited beginAt).symm.trans ran)
  exact ⟨s,u,beginAt,endAt,by rw [← agree]; rfl,move,
    CodeC10OwnerMachine.interval endAt beginAt (Nat.le_succ _)⟩

def Verified (cfg : Limits) (j : Invocation) :=
  Limited (layout cfg j.ctx) j.ctx ∧ ∃ out, done cfg j = some out ∧ j.done = some out ∧
    calls cfg j = j.calls ∧ ∀ vs, j.calls = some vs → ∀ v ∈ vs, At cfg j v

theorem verified (limited : Limited (layout cfg j.ctx) j.ctx) (paid : (done cfg j).isSome) :
    Verified cfg j := by
  obtain ⟨out,ok⟩ := Option.isSome_iff_exists.mp paid
  exact ⟨limited,out,ok,CodeC10OwnerMachine.returned limited ok,called limited ok,
    fun _ ran _ hit => visited limited ok ran hit⟩

end SoraSwap.CodeC10OwnerJournal
