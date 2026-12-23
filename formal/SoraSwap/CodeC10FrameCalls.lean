/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10FrameMachine
import SoraSwap.CodeC10FrameSetup
import SoraSwap.CodeC10FrameWords

/-! Collect services and extract synchronous call arguments using the
log interpreter. The comparison preserves the exact order, ordinals,
registers, argument tape and all refusals at every instruction budget. -/
namespace SoraSwap.CodeC10FrameCalls
open CodeC10Guest (Context State setup initial current top)
open CodeC10FrameMachine (Valid project start preserve step one execute result executed valid returns)
open CodeC10FrameSetup (Admitted)
open CodeC10FrameTrim (args heap)
open CodeC10FrameReader (view)
open CodeC10FrameAccess (Frame)
open CodeC10GuestHistory (Occurrence prepend service entry)
open CodeC10GuestCalls (Invocation relevant)
open CodeC10Region (Memory)
open CodeC10ChildSchema (Spec)
open CodeC10ChildCapture (Tape)
open CodeC10TargetRows (Call)
open CodeC10MemoryPort (single fetch)
open CodeC10ControlStep (fetchAt)

def scan (d : Frame) (input : Memory) (c : Context) : Nat → Nat → State → Option (List Occurrence)
  | 0,_,_ => some []
  | n+1,i,s => do
    let u ← step d input c s
    let xs ← scan d input c n (i+1) u
    return prepend (service c s) i s xs

def history (j : Invocation) := do
  let d ← setup j.ctx j.root j.regs
  scan d (args d j.mem) j.ctx j.steps 0 (initial j.ctx j.root j.regs (heap d j.mem) d)

def calls (j : Invocation) := do
  let _ ← result j.ctx j.root j.regs j.mem j.steps
  let xs ← history j
  return xs.filter relevant

def request (j : Invocation) (v : Occurrence) (c : Call) (address : String)
    (s : Spec) (count : Nat) : Option Tape := do
  let d ← setup j.ctx j.root j.regs
  let st ← execute j.ctx j.root j.regs j.mem v.cut
  let p := view (args d j.mem) st.space
  CodeC10ChildRequest.extract j.image.file (top j.ctx.gas) c address s count
    (current st) (single p) (fetch p)

variable {j : Invocation} {d : Frame} {m : Memory} {c : Context} {s : State}

theorem scanned (ok : Valid c d m s) (n i : Nat) :
    scan d (args d m) c n i (project d s) = CodeC10GuestHistory.scan c n i s := by
  induction n generalizing s i with
  | zero => rfl
  | succ n ih =>
    rw [scan,CodeC10GuestHistory.scan,one ok]
    cases h : CodeC10Guest.step c s with
    | none => rfl
    | some u =>
      simp only [bind,Option.map_some,Option.bind_some,ih (preserve ok h)]
      rfl

theorem recorded (ok : Admitted j) : history j = j.history := by
  obtain ⟨d,init,away⟩ := ok
  simp only [history,Invocation.history,CodeC10GuestHistory.collect,init,bind,Option.bind_some]
  exact scanned (start init away _) _ _

theorem called (ok : Admitted j) : calls j = j.calls := by
  obtain ⟨d,init,away⟩ := ok
  simp only [calls,Invocation.calls,Invocation.done,returns init away,recorded ⟨d,init,away⟩]

theorem requested (ok : Admitted j) (v : Occurrence) (a : Call) (address : String)
    (spec : Spec) (count : Nat) :
    request j v a address spec count = CodeC10ChildRequest.request j v a address spec count := by
  obtain ⟨d,init,away⟩ := ok
  simp only [request,CodeC10ChildRequest.request,init,bind,Option.bind_some,executed init away]
  cases h : CodeC10Guest.execute j.ctx j.root j.regs j.mem v.cut with
  | none => rfl
  | some u =>
    have ready := valid init away h
    obtain ⟨bytes,words⟩ := CodeC10FrameReader.views ready
    simp only [Option.map_some,Option.bind_some,project,CodeC10FrameTrim.same ready,bytes,words]
    rfl

/-- A service cut simultaneously witnesses the byte execution, the masked
execution, the actual instruction and both guest and host read ports. -/
def At (j : Invocation) (v : Occurrence) :=
  v.cut < j.steps ∧ ∃ d u, setup j.ctx j.root j.regs = some d ∧
    CodeC10Guest.execute j.ctx j.root j.regs j.mem v.cut = some u ∧
    Valid j.ctx d j.mem u ∧
    execute j.ctx j.root j.regs j.mem v.cut = some (project d u) ∧
    fetchAt j.image.file u.trail.frame.pc = some (.syscall v.id) ∧
    v = entry v.cut (project d u) v.id ∧
    let space := view (args d j.mem) (project d u).space
    single space = single u.space ∧ fetch space = fetch u.space

theorem visited {vs : List Occurrence} {v : Occurrence} (ok : Admitted j)
    (ran : j.calls = some vs) (hit : v ∈ vs) : At j v := by
  obtain ⟨d,init,away⟩ := ok
  obtain ⟨_,i,lt,u,id,go,inst,rfl⟩ := (CodeC10GuestCalls.enumerates ran).mp hit
  have h := valid init away go
  refine ⟨lt,d,u,init,go,h,?_,inst,rfl,?_⟩
  · rw [executed init away]
    exact congrArg (Option.map (project d)) go
  · dsimp only [project]
    rw [CodeC10FrameTrim.same h]
    exact CodeC10FrameReader.views h

/-- Initial stack and result bytes can vary even when the complete
projected state, including the logs, is observed after any prefix. -/
theorem hidden (init : setup j.ctx j.root j.regs = some d)
    (same : CodeC10GuestPrivacy.Fresh d j.mem m) (n : Nat) :
    args d j.mem = args d m ∧
    execute j.ctx j.root j.regs j.mem n = execute j.ctx j.root j.regs m n := by
  have a : args d j.mem = args d m := by
    funext i
    unfold args
    split
    · exact same.2 i (by assumption)
    · rfl
  have h : heap d j.mem = heap d m := by
    funext i
    unfold heap
    split
    · rename_i b
      exact same.1 i b.1 b.2.2
    · rfl
  exact ⟨a,by simp only [execute,init,bind,Option.bind_some,a,h]⟩

end SoraSwap.CodeC10FrameCalls
