/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeVaultImage

/-!
A symbolic word machine for the registered-vault paths. A path records
the first failed guard or the choices which affect a successful trace.
Absent records are stable across lookups within the same call. Record
the complete keys and expressions, including intermediate publications.
-/
namespace SoraSwap.CodeVaultMachine
open CodeVaultBlocks

inductive Delay where
  | sync | defaultOne | configured
  deriving DecidableEq, Repr

inductive Path where
  | noVault (request : Bool)
  | zero (request : Bool)
  | noUnderlying | noShare | noCustody | self | deposit
  | duplicate | insufficient | noBacking | noDefinition
  | badPrecision (scale : Bool)
  | noShareToBurn (scale : Bool)
  | request (scale : Bool) (delay : Delay)
  | unknown | wrongOwner | closed | early
  | noBinding (ready : Bool)
  | noPayout (ready : Bool)
  | noSource (ready : Bool)
  | claim (ready : Bool)
  deriving DecidableEq, Repr

def Path.action : Path → Action
  | .noVault false | .zero false | .noUnderlying | .noShare | .noCustody | .self
  | .deposit => .deposit
  | .noVault true | .zero true | .duplicate | .insufficient | .noBacking | .noDefinition
  | .badPrecision _ | .noShareToBurn _ | .request .. => .request
  | _ => .claim

def Path.ready : Path → Bool
  | .claim b | .noBinding b | .noPayout b | .noSource b => b
  | _ => false

def Path.scale : Path → Bool
  | .badPrecision b | .noShareToBurn b | .request b _ => b
  | _ => false

def Path.present (p : Path) (i : Nat) : Bool :=
  match i with
  | 1 => p != .noVault false && p != .noVault true
  | 7 => if p.action = .claim then p != .unknown else p == .duplicate
  | 13 => p != .noBinding p.ready
  | 16 => p != .noUnderlying && p != .noBacking && p != .noPayout p.ready
  | 18 => p != .noCustody && p != .noSource p.ready
  | 32 => p != .noShare && p != .noShareToBurn p.scale
  | 41 => p == .request p.scale .configured
  | _ => true

inductive Cell where
  | missing | raw (n : Nat) | lit (index : Nat)
  | saved (reg : Nat) | ret (pc : Nat) | ptr (offset : Nat)
  | vault | rid | qty | authority | height | slot
  | definition | scaleBox | scale | unused
  | key (field : Nat) (arg : Cell) | blob (field : Nat) | tuple (field : Nat)
  | field (index : Nat) | encoded (schema : Nat) (value : Cell)
  | rounded (scale : Cell) | calc (op : Nat) (left right : Cell)
  deriving DecidableEq, Repr

inductive Event where
  | publish (word : Cell)
  | lookup (path : Cell)
  | definition (asset : Cell)
  | test (op : Nat) (left right : Cell)
  | payment (pc op : Nat) (args : List Cell)
  | write (path value : Cell)
  deriving DecidableEq, Repr

inductive End where
  | returned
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

def inputs : Action → List Cell
  | .deposit => [.vault,.qty]
  | .request => [.vault,.rid,.qty]
  | .claim => [.rid]

def saved := [1,2,3,4,5,6,7,8,9,23,24]

def initial (a : Action) : State :=
  ⟨a.entry,fun i => match i with
    | 10 => .ptr 640
    | 11 => .raw (inputs a).length
    | 12 => .ptr 704
    | 13 => .raw 1
    | 31 => .ptr 512
    | _ => if i ∈ saved then .saved i else .missing,
    fun i => if 640 ≤ i ∧ i < 664 then (inputs a)[(i-640)/8]?.getD .missing else .missing,
    768,[]⟩

def restored (s : State) :=
  s.reg 31 = .ptr 512 ∧ s.reg 10 = .ptr 704 ∧ s.reg 11 = .raw 1 ∧ s.mem 704 = .raw 0 ∧
    saved.all (fun i => s.reg i == .saved i) = true

instance (s : State) : Decidable (restored s) := by unfold restored; infer_instance

def offset (i y : Nat) := if y < 128 then i+y else i+y-256

def writable (s : State) (i : Nat) :=
  (320 ≤ i ∧ i < 512) ∨ i = 704 ∨ (768 ≤ i ∧ i < s.next)

instance (s : State) (i : Nat) : Decidable (writable s i) := by unfold writable; infer_instance

def store (s : State) (base : Cell) (y : Nat) (v : Cell) : Option State := do
  let .ptr a := base | none
  let i := offset a y
  guard (i % 8 = 0 ∧ writable s i ∧ v ≠ .missing)
  return {s with mem := fun j => if j = i then v else s.mem j}

def read (p : Path) (s : State) (base : Cell) (y : Nat) : Option Cell := do
  guard (y % 8 = 0)
  match base with
  | .ptr a =>
    let i := offset a y
    guard (writable s i ∨ (640 ≤ i ∧ i < 664))
    guard (s.mem i ≠ .missing)
    return s.mem i
  | .tuple i =>
    guard (y = 8)
    return .field i
  | .definition =>
    guard (y ≤ 56)
    if y = 0 then return .raw (p != .noDefinition).toNat
    if y = 48 then return .scaleBox
    return .unused
  | .scaleBox =>
    if y = 0 then return .raw p.scale.toNat
    guard (y = 8 ∧ p.scale = true)
    return .scale
  | _ => none

end SoraSwap.CodeVaultMachine
