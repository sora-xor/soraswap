/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentImage

/-! Typed symbolic frames for the intent router. Distinguish a missing
definition from a registered asset whose scale defaults to 28. -/
namespace SoraSwap.CodeIntentMachine
open CodeIntentBlocks

inductive Gap where
  | maker | input | output | amount | minimum | bps | deadline | status
  deriving DecidableEq, Repr

def Gap.index : Gap → Nat
  | .maker => 10
  | .input => 2
  | .output => 4
  | .amount => 5
  | .minimum => 6
  | .bps => 7
  | .deadline => 8
  | .status => 9

inductive Leg where
  | zero | self | paid
  deriving DecidableEq, Repr

inductive Delivery where
  | same | zero | paid
  deriving DecidableEq, Repr

inductive Create where
  | duplicate | same | zero | small | negative | excessive | late | nonce
  | missing | bad (explicit : Bool)
  | deposit (explicit self : Bool)
  deriving DecidableEq, Repr

inductive Cancel where
  | wrong | closed | transfer (leg : Leg)
  deriving DecidableEq, Repr

inductive Fill where
  | closed | low | late | self | missing
  | bad (first : Bool)
  | missingOutput (first : Bool)
  | badOutput (first second : Bool)
  | settle (first second : Bool) (delivery : Delivery) (net : Bool) (fee : Leg)
  deriving DecidableEq, Repr

inductive Path where
  | init (self : Bool)
  | create (why : Create)
  | gap (fill : Bool) (field : Gap)
  | cancel (why : Cancel)
  | fill (why : Fill)
  | config | main | state (present solver : Bool)
  deriving DecidableEq, Repr

def Path.action : Path → Action
  | .init _ => .init
  | .create _ => .create
  | .gap false _ | .cancel _ => .cancel
  | .gap true _ | .fill _ => .fill
  | .main => .main
  | .config => .config
  | .state .. => .state

def Path.present (p : Path) (i : Nat) : Bool :=
  match p with
  | .create why => i != 10 || why == .duplicate
  | .gap _ field => i != field.index
  | .state b solver => if i == 37 then solver else b
  | _ => true

def Path.first : Path → Bool
  | .create (.bad d) | .create (.deposit d _) | .fill (.bad d)
  | .fill (.missingOutput d) | .fill (.badOutput d _) | .fill (.settle d _ _ _ _) => d
  | _ => false

def Path.second : Path → Bool
  | .fill (.badOutput _ d) | .fill (.settle _ d _ _ _) => d
  | _ => false

def Path.delivery : Path → Delivery
  | .fill (.settle _ _ d _ _) => d
  | _ => .paid

def Path.net : Path → Bool
  | .fill (.settle _ _ _ paid _) => paid
  | _ => true

def Path.last : Path → Leg
  | .fill (.settle _ _ _ _ l) | .cancel (.transfer l) => l
  | _ => .paid

inductive Cell where
  | missing | raw (n : Nat) | lit (index : Nat)
  | saved (reg : Nat) | ret (pc : Nat) | ptr (offset : Nat)
  | id | input | output | qty | minimum | bps | deadline | nonce
  | vault | treasury | amountOut | authority | height | slot
  | definition (coin : Cell) (found explicit : Bool)
  | scaleBox (coin : Cell) (explicit : Bool)
  | scale (coin : Cell) | unused
  | rounded (amount places : Cell) | decimal (value : Cell)
  | fee (amount rate places : Cell) | net (amount fee : Cell)
  | key (field : Nat) (arg : Cell) | blob (field : Nat) | tuple (field : Nat)
  | field (index : Nat) | encoded (schema : Nat) (value : Cell)
  deriving DecidableEq, Repr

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
  | .init => [.vault,.treasury]
  | .create => [.id,.input,.output,.qty,.minimum,.bps,.deadline,.nonce]
  | .fill => [.id,.amountOut]
  | .cancel | .state => [.id]
  | _ => []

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
    800,[]⟩

def restored (a : Action) (s : State) :=
  s.reg 31 = .ptr 512 ∧ s.reg 10 = .ptr 704 ∧ s.reg 11 = .raw a.width ∧
    saved.all (fun i => s.reg i == .saved i) = true

instance (a : Action) (s : State) : Decidable (restored a s) := by unfold restored; infer_instance

def offset (i y : Nat) := if y < 128 then i+y else i+y-256

def writable (s : State) (i : Nat) :=
  (64 ≤ i ∧ i < 512) ∨ (704 ≤ i ∧ i < 784) ∨ (800 ≤ i ∧ i < s.next)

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

end SoraSwap.CodeIntentMachine
