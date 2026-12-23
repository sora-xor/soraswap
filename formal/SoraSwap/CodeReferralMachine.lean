/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeReferralImage

/-! Symbolic names distinguish the supplied parent, the stored parent
and the selected member. Value cells retain the full key of every read. -/
namespace SoraSwap.CodeReferralMachine
open CodeReferralBlocks

inductive Init where
  | zero | directLow | directHigh | parentLow | parentHigh | total | valid
  deriving DecidableEq, Repr

inductive Link where
  | same | absent | duplicate | valid
  deriving DecidableEq, Repr

inductive Shares where
  | solo | split (member parent : Bool)
  deriving DecidableEq, Repr

inductive Accrual where
  | absent | zero | missing
  | bad (explicit : Bool)
  | self (explicit : Bool)
  | paid (explicit : Bool) (shares : Shares)
  deriving DecidableEq, Repr

inductive Claim where
  | absent | wrong | zero | below | self | paid
  deriving DecidableEq, Repr

inductive Path where
  | init (why : Init)
  | bind (duplicate : Bool)
  | parent (why : Link)
  | accrue (why : Accrual)
  | claim (why : Claim)
  | config | main | mirror (bound parent : Bool)
  deriving DecidableEq, Repr

def Path.action : Path → Action
  | .init _ => .init
  | .bind _ => .bind
  | .parent _ => .parent
  | .accrue _ => .accrue
  | .claim _ => .claim
  | .main => .main
  | .config => .config
  | .mirror .. => .mirror

def Path.mode : Path → Bool
  | .accrue (.bad d) | .accrue (.self d) | .accrue (.paid d _) => d
  | _ => false

def Path.linked : Path → Bool
  | .accrue (.paid _ (.split ..)) => true
  | .mirror _ b => b
  | _ => false

def Path.memberPay : Path → Bool
  | .accrue (.paid _ (.split b _)) => b
  | _ => true

def Path.parentPay : Path → Bool
  | .accrue (.paid _ (.split _ b)) => b
  | _ => false

def Path.bound : Path → Bool
  | .bind b | .mirror b _ => b
  | .parent why => why == .duplicate
  | .claim why => why != .absent
  | .accrue why => why != .absent
  | _ => false

inductive Cell where
  | missing | raw (n : Nat) | lit (index : Nat)
  | saved (reg : Nat) | ret (pc : Nat) | ptr (offset : Nat)
  | member | parent | qty | authority
  | asset | treasury | threshold | direct | upstream
  | definition (coin : Cell) (found explicit : Bool)
  | scaleBox (coin : Cell) (explicit : Bool)
  | scale (coin : Cell) | unused
  | rounded (amount places : Cell) | decimal (value : Cell)
  | share (amount rate places : Cell) | rest (amount share : Cell)
  | addQ (a b : Cell) | addI (a b : Cell)
  | key (field : Nat) (arg : Cell) | blob (key : Cell) | tuple (key : Cell)
  | field (key : Cell) | encoded (schema : Nat) (value : Cell)
  deriving DecidableEq, Repr

def Path.present (p : Path) : Cell → Bool
  | .key _ (.encoded 9 .parent) => p != .parent .absent
  | .key 10 (.encoded 9 .member) => p.linked
  | .key _ (.encoded 9 .member) => p.bound
  | .key _ _ => p.linked
  | _ => true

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
  | .init => [.asset,.treasury,.threshold,.direct,.upstream]
  | .bind | .claim | .mirror => [.member]
  | .parent => [.member,.parent]
  | .accrue => [.member,.qty]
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
    832,[]⟩

def restored (a : Action) (s : State) :=
  s.reg 31 = .ptr 512 ∧ s.reg 10 = .ptr 704 ∧ s.reg 11 = .raw a.width ∧
    saved.all (fun i => s.reg i == .saved i) = true

instance (a : Action) (s : State) : Decidable (restored a s) := by unfold restored; infer_instance

def offset (i y : Nat) := if y < 128 then i+y else i+y-256

def writable (s : State) (i : Nat) :=
  (64 ≤ i ∧ i < 512) ∨ (704 ≤ i ∧ i < 808) ∨ (832 ≤ i ∧ i < s.next)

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

end SoraSwap.CodeReferralMachine
