/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochFill

/-!
One pass of the bounded earlier-order scan. Give each iteration fresh
symbols for the carried offset and capacity and its private returns.
The symbolic frame records only the live inputs to this block. A
back edge, the fill continuation and the abort service have different
observations. In particular a zero contribution does not stop the scan.
-/
namespace SoraSwap.CodeEpochScan
open CodeEpochMachine
open CodeEpochReplay (query)
open CodeEpochBlocks (Program known load)
open CodeC10Policy (Loaded)

inductive Exit where
  | again (offset capacity : Cell)
  | found (capacity : Cell)
  | abort (args : List Cell)
  deriving DecidableEq, Repr

structure Pass where
  exit : Exit
  log : List Event
  deriving DecidableEq, Repr

def preserved := [0,16,168,176,184,192,200,208,216,224,232,240]
def savedValues := [Cell.saved 1,.ptr 704] ++ (saved.drop 1).map Cell.saved
def slots := [24,32,40,56,88,104,120,48,64,96,112] ++ preserved
def live := [Cell.id,.epoch,.side,.tick,.baseScale,.lot,.parameter 0,
  .qty,.matched,.quoteScale,.total] ++ savedValues
def offset := Cell.parameter 1
def carried := Cell.parameter 2
def sp := 512 - 304

def start : State :=
  ⟨4584,fun i => if i = 31 then .ptr sp else if i = 5 then carried else .missing,
    fun i => if i = sp + 128 then offset else
      ((slots.zip live).lookup (i-sp)).getD .missing,832,[]⟩

def finish (s : State) (w : Nat) : Option Exit := do
  if w = 0x60000004 then
    return .abort ([10,11,12,13,14,15].map s.reg)
  guard (s.reg 31 = .ptr sp ∧ slots.map (fun i => s.mem (sp+i)) = live)
  if s.pc = 4584 then return .again (s.mem (sp+128)) (s.reg 5)
  if s.pc = 4639 then return .found (s.mem (sp+136))
  none

def follow (body : Program) (h : Host) : Nat → State → Option Pass
  | 0,_ => none
  | n+1,s => do
    let w ← body.fetch s.pc
    if s.pc = 4584 ∨ s.pc = 4639 ∨ w = 0x60000004 then
      return ⟨← finish s w,s.events.reverse⟩
    follow body h n (← step h s w)

def execute (body : Program) (h : Host) : Option Pass := do
  let w ← body.fetch start.pc
  follow body h 220 (← step h start w)

variable {s : State} {h k : Host} {body : Program} {out : Pass} {fuel : Nat}

def agrees (h k : Host) (out : Pass) := ∀ v ∈ out.log, query v → h v = k v

theorem stable (ok : follow body h fuel s = some out) :
    (∀ v ∈ s.events, v ∈ out.log) ∧ (agrees h k out → follow body k fuel s = some out) := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ fuel ih =>
    rw [follow] at ok ⊢
    cases found : body.fetch s.pc with
    | none => simp [found] at ok
    | some word =>
      simp only [found,Option.bind_eq_bind,Option.bind_some] at ok ⊢
      split
      · rename_i done
        rw [ite_eq_left done] at ok
        refine ⟨?_,fun _ => ok⟩
        simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
        obtain ⟨_,_,rfl⟩ := ok
        simp
      · rename_i go
        rw [ite_eq_right go] at ok
        simp only [Option.bind_eq_some_iff] at ok ⊢
        obtain ⟨u,first,last⟩ := ok
        obtain ⟨pre,change⟩ := CodeEpochReplay.next (k := k) s word first
        obtain ⟨post,tail⟩ := ih last
        exact ⟨fun v hit => post _ (pre v hit),fun same =>
          ⟨u,change (fun v hit => same v (post v hit)),tail same⟩⟩

theorem replay {x : Loaded} (ok : CodeEpochImage.Checked x)
    (ran : execute known h = some out) (same : agrees h k out) :
    execute (load x.file) k = some out := by
  rw [ok.code]
  generalize known = b at ran ⊢
  simp only [execute,Option.bind_eq_bind,Option.bind_eq_some_iff] at ran ⊢
  obtain ⟨w,fetch,u,first,last⟩ := ran
  obtain ⟨post,tail⟩ := stable (k := k) last
  exact ⟨w,fetch,u,(CodeEpochReplay.next start w first).2
    (fun v hit => same v (post v hit)),tail same⟩

inductive Case where
  | exhausted | missing | found | wrongEpoch | cancelled
  | crosses (status matched : Bool)
  deriving DecidableEq, Repr

def row := Cell.key 73 (.encoded 1 (.binary 0x10105 (.parameter 0) offset))
def prior := Cell.field row
def key (i : Nat) := Cell.key i (.encoded 7 prior)
def below := Event.test 4586 0x1010c offset (.lit 55)
def indexed := [below,.lookup row]
def compared := indexed ++ [.publish prior,.publish .id,.test 4634 0x5f .id prior]
def checked := compared ++ [.call 4801 .orderEpoch [prior],.test 4805 0x1010a (.out 4801) .epoch]
def value (i : Nat) (present : Bool) := if present then Cell.field (key i) else .lit 6
def statusLog (status : Bool) :=
  checked ++ [.lookup (key 18),.test 4844 0x1010b (value 18 status) (.lit 21)]
/-- The helper reads the side and limit of this row and returns the side
if the limit accepts the price. A single comparison with the side of the
settled order therefore decides both questions. -/
def tickLog (status : Bool) :=
  statusLog status ++ [.call 4898 .crosses [prior,.tick],.test 4902 0x1010a (.out 4898) .side]
def capacity := Event.call 4862 .capacity [prior,.side,.tick,.baseScale,.lot]
def increase := Cell.binary 0x10143 carried (.out 4862)
def increment := Cell.binary 0x10105 offset (.lit 2)
def corrupt (log : List Event) : Pass :=
  ⟨.abort [.lit 3,.raw 28,.raw 0,.raw 0,.raw 0,.raw 0],log ++ [.publish (.lit 3)]⟩

def spec : Case → Pass
  | .exhausted => corrupt [below]
  | .missing => corrupt indexed
  | .found => ⟨.found carried,compared⟩
  | .wrongEpoch => corrupt checked
  | .cancelled => ⟨.again increment carried,statusLog true⟩
  | .crosses s false => ⟨.again increment carried,tickLog s⟩
  | .crosses s true => ⟨.again increment increase,tickLog s ++ [capacity]⟩

/-- Whether the row has a stored status. A missing one reads as zero. -/
def present : Case → Bool
  | .crosses s _ => s
  | _ => true

def host (c : Case) : Host
  | .test 4586 .. => some (c != .exhausted)
  | .lookup (.key 73 _) => some (c != .missing)
  | .test 4634 .. => some (c == .found)
  | .test 4805 .. => some (c != .wrongEpoch)
  | .lookup (.key 18 _) => some (present c)
  | .test 4844 .. => some (c != .cancelled)
  | .test 4902 .. => some (c matches .crosses _ true)
  | _ => none

set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

theorem casesChecked (c : Case) : execute known (host c) = some (spec c) := by
  cases c with
  | crosses s t => cases s <;> cases t <;> decide +kernel
  | _ => decide +kernel

theorem actual {x : Loaded} (ok : CodeEpochImage.Checked x) (c : Case)
    (same : agrees (host c) h (spec c)) :
    execute (load x.file) h = some (spec c) :=
  replay ok (casesChecked c) same

end SoraSwap.CodeEpochScan
