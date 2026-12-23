/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorImage

/-! Operator calls on canonical service rows. Track whether the optional
unbond and delay keys exist even when a pending withdrawal is zero. -/
namespace SoraSwap.CodeOperatorMachine
open CodeOperatorBlocks

inductive Register where
  | duplicate | zero | saved
  deriving DecidableEq, Repr

inductive Delay where
  | low | high | saved
  deriving DecidableEq, Repr

inductive Accrue where
  | absent | zero | self | paid
  deriving DecidableEq, Repr

inductive Bond where
  | absent | wrong | zero | self | small | sick | active
  deriving DecidableEq, Repr

inductive Claim where
  | absent | wrong | jailed | zero | self | paid
  deriving DecidableEq, Repr

inductive Beat where
  | absent | wrong | small | stale | future | low | high | jailed | active
  deriving DecidableEq, Repr

inductive Request where
  | absent | wrong | zero | short | missing
  | bad (explicit : Bool)
  | saved (explicit previous configured jail : Bool)
  deriving DecidableEq, Repr

inductive Withdraw where
  | absent | wrong | zero (previous : Bool) | early | self | paid
  deriving DecidableEq, Repr

inductive Path where
  | register (result : Register)
  | delay (result : Delay)
  | accrue (result : Accrue)
  | bond (result : Bond)
  | claim (result : Claim)
  | heartbeat (result : Beat)
  | request (result : Request)
  | withdraw (result : Withdraw)
  | main | state (bound : Bool) | unbond (previous configured : Bool)
  deriving DecidableEq, Repr

def Path.action : Path → Action
  | .register _ => .register
  | .delay _ => .delay
  | .accrue _ => .accrue
  | .bond _ => .bond
  | .claim _ => .claim
  | .heartbeat _ => .heartbeat
  | .request _ => .request
  | .withdraw _ => .withdraw
  | .main => .main
  | .state _ => .state
  | .unbond .. => .unbond

def Path.mode : Path → Bool
  | .request (.bad e) | .request (.saved e ..) => e
  | _ => false

def Path.previous : Path → Bool
  | .request (.saved _ b ..) | .withdraw (.zero b) | .unbond b _ => b
  | .withdraw .early | .withdraw .self | .withdraw .paid => true
  | _ => false

def Path.configured : Path → Bool
  | .request (.saved _ _ b _) | .unbond _ b => b
  | _ => false

def Path.bound : Path → Bool
  | .register r => r == .duplicate
  | .state b => b
  | .bond .absent | .claim .absent | .accrue .absent | .request .absent
  | .withdraw .absent | .heartbeat .absent => false
  | _ => true

def Path.wrong : Path → Bool
  | .bond .wrong | .claim .wrong | .request .wrong | .withdraw .wrong | .heartbeat .wrong => true
  | _ => false

def Path.self : Path → Bool
  | .bond .self | .claim .self | .accrue .self | .withdraw .self => true
  | _ => false

def Path.jail : Path → Bool
  | .request (.saved _ _ _ b) => b
  | _ => false

inductive Cell where
  | missing | raw (n : Nat) | lit (index : Nat)
  | saved (reg : Nat) | ret (pc : Nat) | ptr (offset : Nat)
  | id | qty | authority | owner | bondAsset | bondVault | feeAsset | feeVault | minimum
  | slot | health | delay | height | now
  | definition (coin : Cell) (found explicit : Bool)
  | scaleBox (coin : Cell) (explicit : Bool)
  | scale (coin : Cell) | unused
  | rounded (amount places : Cell)
  | addQ (a b : Cell) | subQ (a b : Cell) | addI (a b : Cell)
  | key (field : Nat) (arg : Cell) | blob (key : Cell) | tuple (key : Cell)
  | field (key : Cell) | encoded (schema : Nat) (value : Cell)
  deriving DecidableEq, Repr

def Path.present (p : Path) : Cell → Bool
  | .key 34 (.lit 33) => p.configured
  | .key 29 _ | .key 31 _ => p.previous
  | _ => p.bound

inductive Event where
  | publish (word : Cell)
  | lookup (path : Cell)
  | definition (coin : Cell)
  | explicit (coin : Cell)
  | test (op : Nat) (left right : Cell)
  | payment (pc op : Nat) (args : List Cell)
  | write (path value : Cell)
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

def inputs : Action → List Cell
  | .register => [.id,.owner,.bondAsset,.bondVault,.feeAsset,.feeVault,.minimum]
  | .delay => [.delay]
  | .heartbeat => [.id,.slot,.health]
  | .request | .accrue | .bond => [.id,.qty]
  | .main => []
  | _ => [.id]

def saved := [1,2,3,4,5,6,7,8,9,23,24]

def initial (a : Action) : State :=
  ⟨a.entry,fun i => match i with
    | 10 => .ptr 640
    | 11 => .raw (inputs a).length
    | 12 => .ptr 704
    | 13 => .raw a.width
    | 31 => .ptr 512
    | _ => if i ∈ saved then .saved i else .missing,
    fun i => if 640 ≤ i ∧ i < 704 then (inputs a)[(i-640)/8]?.getD .missing else .missing,
    832,[]⟩

def restored (a : Action) (s : State) :=
  s.reg 31 = .ptr 512 ∧ s.reg 10 = .ptr 704 ∧ s.reg 11 = .raw a.width ∧
    saved.all (fun i => s.reg i == .saved i) = true

instance (a : Action) (s : State) : Decidable (restored a s) := by unfold restored; infer_instance

def offset (i y : Nat) := if y < 128 then i+y else i+y-256

def writable (s : State) (i : Nat) :=
  (64 ≤ i ∧ i < 512) ∨ (704 ≤ i ∧ i < 704 + 7*8) ∨ (832 ≤ i ∧ i < s.next)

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
  | .definition coin found mode =>
    guard (y ≤ 56)
    if y = 0 then return .raw found.toNat
    guard found
    if y = 48 then return .scaleBox coin mode
    return .unused
  | .scaleBox coin mode =>
    if y = 0 then return .raw mode.toNat
    guard (y = 8 ∧ mode)
    return .scale coin
  | .tuple i =>
    guard (y = 8)
    return .field i
  | _ => none

end SoraSwap.CodeOperatorMachine
