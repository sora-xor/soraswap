/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeCoverImage

/-! One symbolic frame at a time. Internal calls record the destination,
argument vector and result slot. The caller's continuation uses only
that result and preserved registers. -/
namespace SoraSwap.CodeCoverMachine
open CodeCoverBlocks

inductive Frame where
  | root (action : Action)
  | ownerCheck | existsCheck | close | balance | move | pay
  deriving DecidableEq, Repr

def Frame.entry : Frame → Nat
  | .root a => a.entry
  | .ownerCheck => 1
  | .existsCheck => 43
  | .close => 150
  | .balance => 1018
  | .move => 2002
  | .pay => 2525

def Frame.width : Frame → Nat
  | .root a => a.width
  | _ => 1

inductive Opening where
  | withdrawal | safeMode | backlog | unconfigured | stale | negative | reversed | width | payout | missing
  deriving DecidableEq, Repr

inductive Pricing where
  | precision | notional | short | long | duration | late | few | many | premium | limit | uncovered | insufficient | sold
  deriving DecidableEq, Repr

inductive Close where
  | reserve | zero | high | corrupt | last | swap
  deriving DecidableEq, Repr

inductive Pay where
  | status | paid | zero | send
  deriving DecidableEq, Repr

inductive Route where
  | owner | status | cash | pay
  deriving DecidableEq, Repr

inductive Push where
  | status | delay | pay
  deriving DecidableEq, Repr

inductive Withdrawal where
  | zero | cash | send
  deriving DecidableEq, Repr

inductive Path where
  | ownerCheck (ok : Bool)
  | existsCheck (found : Bool)
  | move (self : Bool)
  | balance
  | close (stop : Close)
  | pay (stop : Pay)
  | fund (positive : Bool)
  | withdraw (stop : Withdrawal)
  | route (stop : Route)
  | push (stop : Push)
  | opening (stop : Opening)
  | pricing (explicit : Bool) (stop : Pricing)
  deriving DecidableEq, Repr

def Path.frame : Path → Frame
  | .ownerCheck _ => .ownerCheck
  | .existsCheck _ => .existsCheck
  | .move _ => .move
  | .balance => .balance
  | .close _ => .close
  | .pay _ => .pay
  | .fund _ => .root .fund
  | .withdraw _ => .root .withdraw
  | .route _ => .root .route
  | .push _ => .root .push
  | .opening _ | .pricing .. => .root .register

inductive Cell where
  | missing | raw (n : Nat) | lit (index : Nat)
  | saved (reg : Nat) | ptr (offset : Nat)
  | id | qty | authority | src | dst | status | lower | upper | payout | term
  | duration | observations | notional | premium | blockNumber | height | out (site : Nat)
  | cash (vault coin : Cell)
  | unary (op : Nat) (arg : Cell)
  | binary (op : Nat) (a b : Cell)
  | div (op : Nat) (a b digits mode : Cell)
  | definition (coin : Cell) (found explicit : Bool)
  | scaleBox (coin : Cell) (explicit : Bool)
  | scale (coin : Cell) | unused
  | key (field : Nat) (arg : Cell) | blob (key : Cell) | tuple (key : Cell)
  | field (key : Cell) | encoded (schema : Nat) (value : Cell)
  deriving DecidableEq, Repr

/-- After existsCheck, the owner row and the complete policy record
are required. Closing assumes an occupied, dense live list. -/
def Path.present (p : Path) : Cell → Bool
  | .key 5 _ => match p with
    | .existsCheck b => b
    | _ => true
  | _ => true

inductive Event where
  | publish (word : Cell)
  | lookup (path : Cell)
  | definition (coin : Cell)
  | explicit (coin : Cell)
  | call (pc : Nat) (callee : Frame) (args : List Cell)
  | cash (vault coin : Cell)
  | test (pc op : Nat) (left right : Cell)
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

def inputs : Frame → List Cell
  | .root .window | .root .schedule | .root .observation | .root .state => [.id]
  | .root .fund => [.qty]
  | .root .withdraw => [.dst,.qty]
  | .root .register => [.lower,.upper,.payout,.term,.duration,.observations,.notional,.premium]
  | .root .push | .root .route | .existsCheck | .pay => [.id]
  | .close => [.id,.status]
  | .move => [.src,.dst,.qty]
  | _ => []

def saved := [1,2,3,4,5,6,7,8,9,23,24]

def initial (a : Frame) : State :=
  ⟨a.entry,fun i => match i with
    | 10 => .ptr 640
    | 11 => .raw (inputs a).length
    | 12 => .ptr 704
    | 13 => .raw a.width
    | 31 => .ptr 512
    | _ => if i ∈ saved then .saved i else .missing,
    fun i => if 640 ≤ i ∧ i < 704 then (inputs a)[(i-640)/8]?.getD .missing else .missing,
    832,[]⟩

def restored (a : Frame) (s : State) :=
  s.reg 31 = .ptr 512 ∧ s.reg 10 = .ptr 704 ∧ s.reg 11 = .raw a.width ∧
    saved.all (fun i => s.reg i == .saved i) = true

instance (a : Frame) (s : State) : Decidable (restored a s) := by unfold restored; infer_instance

def offset (i y : Nat) := if y < 128 then i+y else i+y-256

def writable (s : State) (i : Nat) :=
  (64 ≤ i ∧ i < 512) ∨ (704 ≤ i ∧ i < 704 + 8*12) ∨ (832 ≤ i ∧ i < s.next)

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

end SoraSwap.CodeCoverMachine
