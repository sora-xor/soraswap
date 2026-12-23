/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10FrameTrim

/-! A second execution with no backing stack array. Only the root
argument table, the external heap and write logs feed the read ports.
Control, fuel, decoding, service ordinals and failure behavior are
the same as for the byte machine. -/
namespace SoraSwap.CodeC10FrameMachine
open CodeC10Guest (Context State top setup initial current action advance nextOrdinal)
open CodeC10GuestISA (Action Reply eval update)
open CodeC10FrameLedger (Sound separate)
open CodeC10FrameReader (view leave)
open CodeC10FrameTrim (args heap trim batch)
open CodeC10Region (Memory Store)
open CodeC10FrameAccess (Frame)
open CodeC10MemoryPort (Space fetch single push)
open CodeC10ControlStep (Bank)
open CodeC10ByteTrace (Trail)
open CodeC10Image (Root)

def project (d : Frame) (s : State) : State := {s with space := trim d s.space}

def reply (input : Memory) (c : Context) (s : State) :=
  let space := view input s.space
  eval (current s) (fetch space) (fun id => c.host s.ordinal id (current s) (single space))

def adjust (input : Memory) (c : Context) (dest : Trail) (a : Action) (b : Bank) (p : Space) :=
  match dest.link with
  | some _ => do
    let i ← CodeC10BytePC.index c.image.file dest.frame.pc
    let d ← CodeC10Directory.descriptor c.image.file i b
    push p d (top c.gas)
  | none => match a with
    | .leave => leave input p b
    | _ => some p

def commit (d : Frame) (input : Memory) (c : Context) (s : State) (dest : Trail)
    (a : Action) (res : Reply) : Option State := do
  let regs := update (current s) res
  let p ← batch d s.space res.stores
  let q ← adjust input c dest a regs p
  return ⟨dest,regs,q,nextOrdinal s.ordinal a⟩

def step (d : Frame) (input : Memory) (c : Context) (s : State) : Option State := do
  let dest ← advance c s
  let a ← action c s
  let res ← reply input c s a
  commit d input c s dest a res

def run (d : Frame) (input : Memory) (c : Context) : Nat → State → Option State
  | 0,s => some s
  | n+1,s => (step d input c s).bind fun u => run d input c n u

def execute (c : Context) (r : Root) (b : Bank) (m : Memory) (n : Nat) := do
  let d ← setup c r b
  run d (args d m) c n (initial c r b (heap d m) d)

def release (c : Context) (d : Frame) (input : Memory) (s : State) :=
  CodeC10Guest.release c d {s with space := view input s.space}

def result (c : Context) (r : Root) (b : Bank) (m : Memory) (n : Nat) := do
  let d ← setup c r b
  let s ← execute c r b m n
  release c d (args d m) s

variable {d : Frame} {m : Memory} {c : Context} {s u : State} {r : Root}
  {b : Bank} {p q : Space} {n : Nat} {t : Trail} {a : Action}

def Valid (c : Context) (d : Frame) (m : Memory) (s : State) :=
  Sound (top c.gas) d m s.space

theorem after (ok : Sound (top c.gas) d m p)
    (move : CodeC10Guest.adjust c t a b p = some q) : Sound (top c.gas) d m q := by
  unfold CodeC10Guest.adjust at move
  generalize t.link = link at move
  cases link with
  | some =>
    simp only [bind,Option.bind_eq_some_iff] at move
    obtain ⟨_,_,_,_,go⟩ := move
    exact CodeC10FrameLedger.enter ok go
  | none =>
    cases a with
    | leave => exact CodeC10FrameLedger.leave ok move
    | _ => cases Option.some.inj move; exact ok

theorem preserve (ok : Valid c d m s) (go : CodeC10Guest.step c s = some u) :
    Valid c d m u := by
  simp only [CodeC10Guest.step,CodeC10Guest.commit,bind,pure,Option.bind_eq_some_iff,
    Option.some.injEq] at go
  obtain ⟨_,_,_,_,_,_,_,written,_,moved,rfl⟩ := go
  exact after (CodeC10FrameLedger.batch ok written) moved

theorem preserved (ok : Valid c d m s) (go : CodeC10Guest.run c n s = some u) :
    Valid c d m u := by
  induction n generalizing s with
  | zero => cases Option.some.inj go;exact ok
  | succ n ih =>
    obtain ⟨v,first,next⟩ := Option.bind_eq_some_iff.mp go
    exact ih (preserve ok first) next

theorem start (init : setup c r b = some d) (away : separate d) (m : Memory) :
    Valid c d m (initial c r b m d) :=
  CodeC10FrameLedger.initial (CodeC10Guest.admitted init).2.1 away m

theorem valid (init : setup c r b = some d) (away : separate d)
    (go : CodeC10Guest.execute c r b m n = some s) : Valid c d m s := by
  rw [CodeC10Guest.execute,init,Option.bind_some] at go
  exact preserved (start init away m) go

theorem adjusted (ok : Sound (top c.gas) d m p) (t : Trail) (a : Action) (b : Bank) :
    adjust (args d m) c t a b (trim d p) = (CodeC10Guest.adjust c t a b p).map (trim d) := by
  unfold adjust CodeC10Guest.adjust
  cases t.link with
  | some =>
    simp only [bind]
    cases CodeC10BytePC.index c.image.file t.frame.pc with
    | none => rfl
    | some i =>
      simp only [Option.bind_some]
      cases CodeC10Directory.descriptor c.image.file i b with
      | none => rfl
      | some f => exact CodeC10FrameTrim.entered d f p _
  | none =>
    cases a with
    | leave => exact CodeC10FrameTrim.left ok _
    | _ => rfl

theorem answered (ok : Valid c d m s) :
    reply (args d m) c (project d s) = CodeC10Guest.reply c s := by
  obtain ⟨one,many⟩ := CodeC10FrameReader.views ok
  unfold reply CodeC10Guest.reply
  dsimp only [project]
  rw [CodeC10FrameTrim.same ok,one,many]
  rfl

theorem committed (ok : Valid c d m s) (t : Trail) (a : Action) (v : Reply) :
    commit d (args d m) c (project d s) t a v =
      (CodeC10Guest.commit c s t a v).map (project d) := by
  unfold commit CodeC10Guest.commit
  have cur : current (project d s) = current s := rfl
  rw [cur]
  dsimp only [project,bind,pure]
  rw [CodeC10FrameTrim.batches]
  cases h : CodeC10MemoryPort.writes s.space v.stores with
  | none => rfl
  | some p =>
    simp only [Option.map_some,Option.bind_some]
    rw [adjusted (c := c) (CodeC10FrameLedger.batch ok h)]
    cases CodeC10Guest.adjust c t a (update (current s) v) p <;> rfl

theorem one (ok : Valid c d m s) :
    step d (args d m) c (project d s) = (CodeC10Guest.step c s).map (project d) := by
  have pc : advance c (project d s) = advance c s := rfl
  have act : action c (project d s) = action c s := rfl
  simp only [step,CodeC10Guest.step,pc,act,answered ok,bind]
  cases advance c s with
  | none => rfl
  | some t =>
    cases action c s with
    | none => rfl
    | some a =>
      simp only [Option.bind_some]
      cases CodeC10Guest.reply c s a with
      | none => rfl
      | some res => exact committed ok t a res

theorem many (ok : Valid c d m s) (n : Nat) :
    run d (args d m) c n (project d s) = (CodeC10Guest.run c n s).map (project d) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [run,CodeC10Guest.run,one ok]
    cases e : CodeC10Guest.step c s with
    | none => rfl
    | some t => exact ih (preserve ok e)

theorem executed (init : setup c r b = some d) (away : separate d) (m : Memory) (n : Nat) :
    execute c r b m n = (CodeC10Guest.execute c r b m n).map (project d) := by
  simp only [execute,CodeC10Guest.execute,bind,init,Option.bind_some]
  exact many (start init away m) n

theorem released (ok : Valid c d m s) :
    release c d (args d m) (project d s) = CodeC10Guest.release c d s := by
  unfold release CodeC10Guest.release
  dsimp only [project]
  rw [CodeC10FrameTrim.same ok]
  have sound : Sound (top c.gas) d m s.space := ok
  generalize s.space = p at sound ⊢
  rcases p with ⟨_|⟨slot,_|⟨_,_⟩⟩,l⟩
  · rfl
  · simp only [view]
    split
    · rename_i go
      simp only [go]
      have pass := go.2
      unfold CodeC10FrameReturn.close at pass
      split at pass
      · rename_i done
        apply congrArg some
        rw [← go.1]
        exact CodeC10FrameReader.packet sound (go.1.symm ▸ done.2 :
          CodeC10FrameReturn.finish slot.desc slot.writes (CodeC10ByteTrace.bank s.trail s.regs))
      · contradiction
    · rename_i fail
      simp [fail]
  · rfl

theorem returns (init : setup c r b = some d) (away : separate d) (m : Memory) (n : Nat) :
    result c r b m n = CodeC10Guest.result c r b m n := by
  rw [result,executed init away]
  simp only [CodeC10Guest.result,CodeC10Guest.execute,bind,init,Option.bind_some]
  cases go : CodeC10Guest.run c n (initial c r b m d) with
  | none => rfl
  | some u => exact released (preserved (start init away m) go)

theorem erased (init : setup c r b = some d) (away : separate d) (i : Nat)
    (hidden : CodeC10FrameAccess.floor ≤ i ∨ CodeC10Region.inside d.args i ∨
      CodeC10Region.inside d.results i)
    (go : execute c r b m n = some s) : s.space.mem i = 0 := by
  rw [executed init away,Option.map_eq_some_iff] at go
  obtain ⟨u,_,rfl⟩ := go
  simp only [project,trim,heap]
  split
  · rename_i test
    exact (hidden.elim (Nat.not_le.mpr test.1)
      (fun h => h.elim test.2.1 test.2.2)).elim
  · rfl

end SoraSwap.CodeC10FrameMachine
