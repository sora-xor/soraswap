/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSeedLink

/-! One symbolic frame at a time. Internal calls record the destination,
argument vector and result slot. The caller's continuation uses only
that result and preserved registers. -/
namespace SoraSwap.CodeSeedMachine
open CodeSeedBlocks

inductive Frame where
  | root (action : Action)
  | ownerCheck | move
  deriving DecidableEq, Repr

def Frame.entry : Frame → Nat
  | .root a => a.entry
  | .ownerCheck => 1
  | .move => 466

def Frame.width : Frame → Nat
  | .root a => a.width
  | _ => 1

inductive Init where
  | assets | subjectOwner | factoryOwner | factorySubject | guardianOwner | guardianSubject | guardianFactory | valid
  deriving DecidableEq, Repr

inductive Seed where
  | paused | authority | base | quote | shares | valid
  deriving DecidableEq, Repr

inductive Pause where
  | invalid | resume | owner | guardian | denied
  deriving DecidableEq, Repr

inductive Path where
  | ownerCheck (authorized : Bool)
  | move (self : Option Bool)
  | subject | config | main | count | state
  | initSeed (stop : Init)
  | seed (stop : Seed)
  | permission (validName : Option Bool) (enabled : Bool)
  | pause (stop : Pause)
  deriving DecidableEq, Repr

def Path.frame : Path → Frame
  | .ownerCheck _ => .ownerCheck
  | .move _ => .move
  | .subject => .root .subject
  | .config => .root .config
  | .main => .root .main
  | .count => .root .count
  | .state => .root .state
  | .initSeed _ => .root .initSeed
  | .seed _ => .root .seed
  | .permission .. => .root .permission
  | .pause _ => .root .pause

inductive Cell where
  | missing | raw (n : Nat) | lit (index : Nat)
  | saved (reg : Nat) | ptr (offset : Nat)
  | authority | subject | pool | baseAsset | quoteAsset | factory | guardian
  | baseQty | quoteQty | src | dst | asset | qty | json | name | paused
  | blockNumber | height | out (site : Nat)
  | binary (op : Nat) (a b : Cell)
  | jsonResult (found : Bool)
  | blob (key : Nat) | tuple (key : Nat)
  | field (key : Nat) | encoded (schema : Nat) (value : Cell)
  deriving DecidableEq, Repr

inductive Event where
  | publish (word : Cell)
  | lookup (key : Nat)
  | call (pc : Nat) (callee : Frame) (args : List Cell)
  | nested (pc : Nat) (receiver binding : Cell) (args : List Cell) (offset : Nat)
  | readName (obj key : Cell)
  | permission (pc op : Nat) (who payload : Cell)
  | test (pc op : Nat) (left right : Cell)
  | payment (pc op : Nat) (args : List Cell)
  | write (key : Nat) (value : Cell)
  deriving DecidableEq, Repr

inductive End where
  | returned (values : List Cell)
  | aborted (table code : Nat)
  deriving DecidableEq, Repr

structure Result where
  final : End
  log : List Event
  deriving DecidableEq, Repr

structure State where
  pc : Nat
  bank : Nat → Cell
  mem : Nat → Cell
  next : Nat
  events : List Event

def State.reg (s : State) (i : Nat) := if i = 0 then Cell.raw 0 else s.bank i

def State.put (s : State) (i : Nat) (v : Cell) :=
  {s with bank := fun r => if r = i then v else s.bank r}

def State.record (s : State) (e : Event) := {s with events := e :: s.events}

def State.reply (s : State) (v : Cell) := s.put 10 v

def inputs : Frame → List Cell
  | .root .initSeed => [.pool,.baseAsset,.quoteAsset,.factory,.guardian]
  | .root .seed => [.baseQty,.quoteQty]
  | .root .permission => [.json,.missing]
  | .root .pause => [.paused]
  | .move => [.src,.dst,.asset,.qty]
  | _ => []

def saved := [1,2,3,4,5,6,7,8,9,23,24]

def initial (a : Frame) (enabled : Bool) : State :=
  ⟨a.entry,fun i => match i with
    | 10 => .ptr 640
    | 11 => .raw (inputs a).length
    | 12 => .ptr 704
    | 13 => .raw a.width
    | 31 => .ptr 512
    | _ => if i ∈ saved then .saved i else .missing,
    fun i => if a = .root .permission ∧ i = 648 then .raw enabled.toNat
      else if 640 ≤ i ∧ i < 704 then (inputs a)[(i-640)/8]?.getD .missing else .missing,
    832,[]⟩

def restored (a : Frame) (s : State) :=
  s.reg 31 = .ptr 512 ∧ s.reg 10 = .ptr 704 ∧ s.reg 11 = .raw a.width ∧
    saved.all (fun i => s.reg i == .saved i) = true

instance (a : Frame) (s : State) : Decidable (restored a s) := by unfold restored; infer_instance

def offset (i y : Nat) := if y < 128 then i+y else i+y-256

def writable (s : State) (i : Nat) :=
  (64 ≤ i ∧ i < 512) ∨ (704 ≤ i ∧ i < 704 + 8*8) ∨ (832 ≤ i ∧ i < s.next)

instance (s : State) (i : Nat) : Decidable (writable s i) := by unfold writable; infer_instance

def store (s : State) (base : Cell) (y : Nat) (v : Cell) : Option State := do
  let .ptr a := base | none
  let i := offset a y
  guard (i % 8 = 0 ∧ writable s i ∧ v ≠ .missing)
  return {s with mem := fun j => if j = i then v else s.mem j}

def read (s : State) (base : Cell) (y : Nat) : Option Cell := do
  guard (y % 8 = 0)
  match base with
  | .ptr a =>
    let i := offset a y
    guard (writable s i ∨ (640 ≤ i ∧ i < 704))
    guard (s.mem i ≠ .missing)
    return s.mem i
  | .jsonResult found =>
    if y = 0 then return .raw found.toNat
    guard (y = 8 ∧ found)
    return .name
  | .tuple i =>
    guard (y = 8)
    return .field i
  | _ => none

end SoraSwap.CodeSeedMachine
