/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10GuestCatalog

/-! Execute strict C10 prefixes. The environment supplies the initial
registers, initial memory, gas limit and a host response function.
There is no independently submitted bank, store log or frame per step.
Extra runtime checks such as gas exhaustion may further restrict runs. -/
namespace SoraSwap.CodeC10Guest
open CodeC10BytePC (Word index)
open CodeC10Image (File Root)
open CodeC10Policy (Loaded)
open CodeC10ByteTrace (Trail bank beginAt extend replayFrom replay)
open CodeC10ControlStep (Bank fetchAt tick)
open CodeC10GuestISA (Action Host Reply update eval lower)
open CodeC10FrameAccess (Frame floor root layout)
open CodeC10Region (Memory)
open CodeC10MemoryPort (Space single fetch writes push pop)
open CodeC10MemoryView (Slot fresh delivered)
open CodeC10Directory (descriptor)
open CodeC10FrameReturn (close)

structure Context where
  image : Loaded
  gas : Nat
  host : Host

structure State where
  trail : Trail
  regs : Bank
  space : Space
  ordinal : Nat

def top (gas : Nat) :=
  let bound := min 4194304 (max 65536 (4*gas))
  floor + (bound - bound % 16)

def prepare (gas : Nat) (b : Bank) :=
  CodeC10WordMemory.put b 31 (BitVec.ofNat 64 (top gas))

def setup (c : Context) (r : Root) (b : Bank) : Option Frame := do
  let d ← descriptor c.image.file (r.address / 4) (prepare c.gas b)
  guard (root d (top c.gas))
  return d

def initial (c : Context) (r : Root) (b : Bank) (m : Memory) (d : Frame) : State :=
  ⟨beginAt c.image.file r,prepare c.gas b,⟨[fresh d],m⟩,0⟩

def current (s : State) := bank s.trail s.regs

def advance (c : Context) (s : State) :=
  extend s.trail (tick c.image.file s.trail.frame (current s))

def action (c : Context) (s : State) :=
  (fetchAt c.image.file s.trail.frame.pc).bind (lower c.image.file)

def reply (c : Context) (s : State) :=
  eval (current s) (fetch s.space) (fun id => c.host s.ordinal id (current s) (single s.space))

def adjust (c : Context) (dest : Trail) (a : Action) (b : Bank) (p : Space) : Option Space :=
  match dest.link with
  | some _ => do
    let i ← index c.image.file dest.frame.pc
    let d ← descriptor c.image.file i b
    push p d (top c.gas)
  | none => match a with
    | .leave => pop p b
    | _ => some p

def nextOrdinal (n : Nat) : Action → Nat
  | .service _ => n+1
  | _ => n

def commit (c : Context) (s : State) (dest : Trail) (a : Action) (res : Reply) :
    Option State := do
  let regs := update (current s) res
  let p ← writes s.space res.stores
  let q ← adjust c dest a regs p
  return ⟨dest,regs,q,nextOrdinal s.ordinal a⟩

def step (c : Context) (s : State) : Option State := do
  let dest ← advance c s
  let a ← action c s
  let res ← reply c s a
  commit c s dest a res

def run (c : Context) : Nat → State → Option State
  | 0,s => some s
  | n+1,s => (step c s).bind fun u => run c n u

def execute (c : Context) (r : Root) (b : Bank) (m : Memory) (n : Nat) :=
  (setup c r b).bind fun d => run c n (initial c r b m d)

/-- Return only the checked root result region and its initialized bytes.
The descriptor has to agree with the original root table. -/
def release (c : Context) (d : Frame) (s : State) : Option CodeC10Region.Store :=
  match s.space.frames with
  | [slot] =>
    if slot.desc = d ∧ close c.image s.trail d slot.writes s.regs = some .returned
    then some (delivered d.results s.space.mem)
    else none
  | _ => none

def result (c : Context) (r : Root) (b : Bank) (m : Memory) (n : Nat) := do
  let d ← setup c r b
  let s ← run c n (initial c r b m d)
  release c d s

variable {c : Context} {s u : State} {n : Nat} {r : Root} {b : Bank} {m : Memory} {d : Frame}

theorem boundary (gas : Nat) :
    floor + 65536 ≤ top gas ∧ top gas ≤ floor + 4194304 ∧ top gas % 16 = 0 := by
  dsimp only [top,floor]
  omega

theorem admitted (ok : setup c r b = some d) :
    descriptor c.image.file (r.address / 4) (prepare c.gas b) = some d ∧
    root d (top c.gas) ∧ layout d (top c.gas) := by
  simp only [setup,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,found,_,g,rfl⟩ := ok
  simp [guard] at g
  exact ⟨found,g,((Bool.and_eq_true_iff.mp g).1 |> Bool.and_eq_true_iff.mp).1⟩

theorem control (ok : step c s = some u) : advance c s = some u.trail := by
  simp only [step,commit,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,dest,_,_,_,_,_,_,_,_,rfl⟩ := ok
  exact dest

theorem projects (ok : run c n s = some u) :
    ∃ bs, bs.length = n ∧ replayFrom c.image.file s.trail bs = some u.trail := by
  induction n generalizing s with
  | zero =>
    cases Option.some.inj ok
    exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    rw [run] at ok
    obtain ⟨v,hit,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨bs,len,tail⟩ := ih more
    refine ⟨s.regs::bs,by simp [len],?_⟩
    change (advance c s).bind _ = _
    rw [control hit,Option.bind_some]
    exact tail

theorem trace (ok : execute c r b m n = some u) :
    ∃ bs, bs.length = n ∧ replay c.image.file r bs = some u.trail := by
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ok
  exact projects ran

theorem released {packet} (entry : r ∈ c.image.directory)
    (ok : result c r b m n = some packet) :
    ∃ d u slot, setup c r b = some d ∧ execute c r b m n = some u ∧
      u.space.frames = [slot] ∧ slot.desc = d ∧
      CodeC10FrameReturn.Released (top := top c.gas)
        c.image u.trail d slot.writes u.regs .returned ∧
      packet = delivered d.results u.space.mem := by
  simp only [result,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨d,h,u,ran,pass⟩ := ok
  rw [release] at pass
  split at pass <;> try contradiction
  rename_i slot fs
  split at pass <;> try contradiction
  rename_i ready
  obtain ⟨bs,_,path⟩ := projects ran
  have done := CodeC10FrameReturn.release (bs := bs) entry path (admitted h).2.2 ready.2
  exact ⟨d,u,slot,h,Option.bind_eq_some_iff.mpr ⟨d,h,ran⟩,fs,ready.1,done,
    (Option.some.inj pass).symm⟩

end SoraSwap.CodeC10Guest
