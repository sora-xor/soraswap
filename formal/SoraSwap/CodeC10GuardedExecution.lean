/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10GuardedImage
import SoraSwap.CodeEpochReplay

/-!
The nine frames use the auction interpreter's symbolic memory, register
and service semantics. Change only the entry and handler addresses and
the scalar table used to read the result count. A successful execution
includes all guard calls, publications and the restored return or abort.
-/
namespace SoraSwap.CodeC10Guarded
open CodeC10Image (File)
open CodeEpochMachine (State Cell Event Result Host restored initial)
open CodeEpochReplay (query Stable)

def Program.fetch (p : Program) (k : Kind) (pc : Nat) : Option Nat := do
  if (site k).entry ≤ pc then p.main[pc - (site k).entry]?
  else
    guard ((site k).handler ≤ pc)
    p.abort[pc - (site k).handler]?

/-- The checked CS1 result is a single unit. The only scalar load in the
    entire helper is the corresponding count, verified in the same file. -/
def step (k : Kind) (host : Host) (s : State) (w : Nat) :=
  if CodeC10Word.opcode w = 0x35 then
    if CodeC10Word.decode w = some (.literal 0x35 11 (site k).count) then
      some ({s with pc := s.pc + 1}.put 11 (.raw 1))
    else none
  else CodeEpochMachine.step host s w

def finish (s : State) (w : Nat) : Option Result := do
  if w = 0x48004000 then
    guard (restored .move s ∧ s.mem 704 = .raw 0)
    return ⟨.returned [s.mem 704],s.events.reverse⟩
  guard (w = 0x60000004)
  let .lit table := s.reg 10 | none
  let .raw id := s.reg 11 | none
  guard ([12,13,14,15].all (fun i => s.reg i == .raw 0))
  return ⟨.aborted table id,s.events.reverse⟩

def run (p : Program) (k : Kind) (host : Host) : Nat → State → Option Result
  | 0,_ => none
  | fuel+1,s => do
    let w ← p.fetch k s.pc
    if w = 0x48004000 ∨ w = 0x60000004 then finish s w
    else run p k host fuel (← step k host s w)

def execute (p : Program) (k : Kind) (host : Host) :=
  run p k host 68 {initial .move with pc := (site k).entry}

def interpret (f : File) (k : Kind) (host : Host) := execute (extract f k) k host

variable {f : File} {k : Kind} {host other : Host} {p : Program} {s : State} {r : Result}

theorem next (k : Kind) (s : State) (w : Nat) : Stable s (fun h => step k h s w) := by
  intro h g t ok
  by_cases scalar : CodeC10Word.opcode w = 0x35
  · simp only [step,scalar,ite_true] at ok ⊢
    split at ok
    · rename_i hit
      cases Option.some.inj ok
      exact ⟨fun _ mem => mem,fun _ => ite_eq_left hit⟩
    · contradiction
  · simp only [step,scalar,ite_false] at ok ⊢
    exact CodeEpochReplay.next s w ok

private theorem finished {w : Nat} (ok : finish s w = some r) : r.log = s.events.reverse := by
  unfold finish at ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,rfl⟩ := ok
    rfl
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,ok⟩ := ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,rfl⟩ := ok
    rfl

/-- A different host can withhold replies, or change any reply outside
    the queries recorded by this run, without affecting its trace. -/
theorem replay {fuel : Nat} (ok : run p k host fuel s = some r) :
    (∀ v ∈ s.events, v ∈ r.log) ∧
    ((∀ v ∈ r.log, query v → host v = other v) → run p k other fuel s = some r) := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ fuel ih =>
    rw [run] at ok ⊢
    cases found : p.fetch k s.pc with
    | none => simp [found] at ok
    | some word =>
      simp only [found,Option.bind_eq_bind,Option.bind_some] at ok ⊢
      split
      · rename_i stop
        rw [ite_eq_left stop] at ok
        exact ⟨by simp [finished ok],fun _ => ok⟩
      · rename_i go
        rw [ite_eq_right go] at ok
        simp only [Option.bind_eq_some_iff] at ok ⊢
        obtain ⟨u,first,last⟩ := ok
        obtain ⟨pre,change⟩ := @next k s word host other u first
        obtain ⟨post,tail⟩ := ih last
        exact ⟨fun v hit => post _ (pre v hit),fun same =>
          ⟨u,change (fun v hit => same v (post v hit)),tail same⟩⟩

def positive (k : Kind) := Event.test ((site k).entry + 16) 0x1014e .qty (.lit (site k).zero)
def equal (k : Kind) := Event.test ((site k).entry + 23) 0x5f .dst .src
def packet (k : Kind) := Event.payment (card k).pc 0x2c [.src,.dst,.asset,.qty,.raw 0]

def replies (k : Kind) (pay same : Bool) : Host := fun e =>
  if e = positive k then some pay else if e = equal k then some same else none

def expected (k : Kind) (pay same : Bool) : Result :=
  if !pay then ⟨.returned [.raw 0],[positive k]⟩
  else
    let tests := [positive k,.publish .src,.publish .dst,equal k]
    if same then ⟨.aborted (site k).table k.source.error,tests ++ [.publish (.lit (site k).table)]⟩
    else ⟨.returned [.raw 0],tests ++
      [.publish .src,.publish .dst,.publish .asset,.publish .qty,.publish (.raw 0),packet k]⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem traces (k : Kind) (pay same : Bool) :
    execute (program k) k (replies k pay same) = some (expected k pay same) := by
  cases k <;> cases pay <;> cases same <;> decide +kernel

theorem executed (image : Verified f k) {pay same : Bool}
    (qty : host (positive k) = some pay)
    (eq : pay = true → host (equal k) = some same) :
    interpret f k host = some (expected k pay same) := by
  rw [interpret,image.code]
  apply (replay (traces k pay same)).2
  intro e mem observed
  cases pay <;> cases same <;> simp [expected] at mem
  all_goals
    simp only [positive,equal,packet] at mem qty eq
    grind [replies,positive,equal,CodeEpochReplay.query]

end SoraSwap.CodeC10Guarded
