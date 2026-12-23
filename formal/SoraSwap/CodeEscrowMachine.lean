/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEscrowImage

/-! The event ID and code are distinct from ordinary method arguments.
The public state query has six output cells. -/
namespace SoraSwap.CodeEscrowMachine
open CodeEscrowBlocks

inductive Exit where
  | accept | trigger | cancel | refund
  deriving DecidableEq, Repr

def Exit.action : Exit → Action
  | .accept => .accept
  | .trigger => .trigger
  | .cancel => .cancel
  | .refund => .refund

inductive Gap where
  | maker | taker | asset | amount | expiry | code | status
  deriving DecidableEq, Repr

def Gap.index : Gap → Nat
  | .maker => 26
  | .taker => 14
  | .asset => 20
  | .amount => 16
  | .expiry => 12
  | .code => 11
  | .status => 7

inductive Create where
  | duplicate | zero | expired
  | invalid (timed : Bool) | self (timed : Bool) | paid (timed : Bool)
  deriving DecidableEq, Repr

inductive Leg where
  | zero | self | paid
  deriving DecidableEq, Repr

inductive Take where
  | closed | mismatch | expired | transfer (timed : Bool) (leg : Leg)
  deriving DecidableEq, Repr

inductive Cancel where
  | wrong | closed | transfer (leg : Leg)
  deriving DecidableEq, Repr

inductive Refund where
  | closed | noExpiry | live | transfer (leg : Leg)
  deriving DecidableEq, Repr

inductive Path where
  | create (why : Create)
  | invalid (hasId : Bool)
  | gap (exit : Exit) (missing : Gap)
  | wrong (timed : Bool)
  | take (triggered : Bool) (why : Take)
  | cancel (why : Cancel)
  | refund (why : Refund)
  | main | config | state (present : Bool)
  deriving DecidableEq, Repr

def Path.action : Path → Action
  | .create _ => .create
  | .invalid _ | .take true _ => .trigger
  | .gap e _ => e.action
  | .wrong _ | .take false _ => .accept
  | .cancel _ => .cancel
  | .refund _ => .refund
  | .main => .main
  | .config => .config
  | .state _ => .state

def Path.timed : Path → Bool
  | .create (.invalid t) | .create (.self t) | .create (.paid t) | .wrong t
  | .take _ (.transfer t _) => t
  | .refund .noExpiry => false
  | _ => true

def Path.leg : Path → Leg
  | .take _ (.transfer _ l) | .cancel (.transfer l) | .refund (.transfer l) => l
  | .create (.self _) => .self
  | _ => .paid

def Path.present (p : Path) (i : Nat) : Bool :=
  match p with
  | .create why => i != 26 || why == .duplicate
  | .gap _ field => i != field.index
  | .state b => b
  | _ => true

def Path.event (p : Path) (i : Nat) : Bool :=
  match p with
  | .invalid b => i == 32 && b
  | _ => true

inductive Cell where
  | missing | raw (n : Nat) | lit (index : Nat)
  | saved (reg : Nat) | ret (pc : Nat) | ptr (offset : Nat)
  | id | taker | asset | qty | expiry | code | authority | height | slot
  | json | option (field : Nat) (present : Bool) | eventId | eventCode
  | key (field : Nat) (arg : Cell) | blob (field : Nat) | tuple (field : Nat)
  | field (index : Nat) | encoded (schema : Nat) (value : Cell)
  | calc (op : Nat) (left right : Cell)
  deriving DecidableEq, Repr

inductive Event where
  | publish (word : Cell)
  | lookup (path : Cell)
  | event (key : Nat)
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
  | .create => [.id,.taker,.asset,.qty,.expiry,.code]
  | .accept => [.id,.code]
  | .cancel | .refund | .state => [.id]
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
    fun i => if 640 ≤ i ∧ i < 688 then (inputs a)[(i-640)/8]?.getD .missing else .missing,
    768,[]⟩

def restored (a : Action) (s : State) :=
  s.reg 31 = .ptr 512 ∧ s.reg 10 = .ptr 704 ∧ s.reg 11 = .raw a.width ∧
    saved.all (fun i => s.reg i == .saved i) = true

instance (a : Action) (s : State) : Decidable (restored a s) := by unfold restored; infer_instance

def offset (i y : Nat) := if y < 128 then i+y else i+y-256

def writable (s : State) (i : Nat) :=
  (128 ≤ i ∧ i < 512) ∨ (704 ≤ i ∧ i < 752) ∨ (768 ≤ i ∧ i < s.next)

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
    guard (writable s i ∨ (640 ≤ i ∧ i < 688))
    guard (s.mem i ≠ .missing)
    return s.mem i
  | .option i found =>
    if y = 0 then return .raw found.toNat
    guard (found ∧ y = 8)
    if i = 32 then return .eventId
    if i = 33 then return .eventCode
    none
  | .tuple i =>
    guard (y = 8)
    return .field i
  | _ => none

end SoraSwap.CodeEscrowMachine
