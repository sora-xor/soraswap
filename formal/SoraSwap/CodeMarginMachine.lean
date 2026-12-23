/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginImage

/-! Portfolio margin calls. Preserve the distinction between a market
name supplied by the caller and a market loaded from an account. -/
namespace SoraSwap.CodeMarginMachine
open CodeMarginBlocks

inductive Register where
  | duplicate | lowWeight | highWeight | lowThreshold | highThreshold | saved
  deriving DecidableEq, Repr

inductive Configure where
  | missing | wrong | low | high | saved
  deriving DecidableEq, Repr

inductive Recalc where
  | zero | normal | shifted
  deriving DecidableEq, Repr

inductive Deposit where
  | missing | zero | wrong | other | self (fresh : Bool) | opened | added (mode : Recalc)
  deriving DecidableEq, Repr

inductive Withdraw where
  | absent | wrong | zero | short | checked (mode : Recalc) (safe : Bool)
  deriving DecidableEq, Repr

inductive Approve where
  | absent | wrong | other | short | saved
  deriving DecidableEq, Repr

inductive Lock where
  | missing | wrong | absent | other | zero | denied (approved : Bool) | saved (shift : Bool)
  deriving DecidableEq, Repr

inductive Release where
  | missing | wrong | absent | other | zero | short | saved (mode : Recalc)
  deriving DecidableEq, Repr

inductive Liquidate where
  | absent | healthy | missing | settled (explicit configured cap positive : Bool)
  deriving DecidableEq, Repr

inductive Path where
  | register (r : Register)
  | configure (r : Configure)
  | deposit (r : Deposit)
  | withdraw (r : Withdraw)
  | approve (r : Approve)
  | lock (r : Lock)
  | release (r : Release)
  | liquidate (r : Liquidate)
  | main | market (exists_ : Bool) | health (exists_ : Bool)
  | approval (stored : Bool) | penalty (stored : Bool)
  deriving DecidableEq, Repr

def Path.action : Path → Action
  | .register _ => .register
  | .configure _ => .configure
  | .deposit _ => .deposit
  | .withdraw _ => .withdraw
  | .approve _ => .approve
  | .lock _ => .lock
  | .release _ => .release
  | .liquidate _ => .liquidate
  | .main => .main
  | .market _ => .market
  | .health _ => .health
  | .approval _ => .approval
  | .penalty _ => .penalty

def Path.bound : Path → Bool
  | .health b => b
  | .deposit .opened | .deposit (.self true) | .withdraw .absent | .approve .absent
  | .lock .absent | .release .absent | .liquidate .absent => false
  | _ => true

def Path.listed : Path → Bool
  | .market b => b
  | .register r => r == .duplicate
  | .configure .missing | .deposit .missing | .lock .missing | .release .missing => false
  | _ => true

def Path.approved : Path → Bool
  | .approval b | .lock (.denied b) => b
  | _ => true

def Path.configured : Path → Bool
  | .penalty b | .liquidate (.settled _ b ..) => b
  | _ => false

def Path.mode : Path → Recalc
  | .withdraw (.checked c _) | .deposit (.added c) | .release (.saved c) => c
  | .lock (.saved b) => if b then .shifted else .normal
  | _ => .zero

inductive Cell where
  | missing | raw (n : Nat) | lit (index : Nat)
  | saved (reg : Nat) | ret (pc : Nat) | ptr (offset : Nat)
  | id | qty | authority | market | asset | vault | weight | threshold | penalty
  | definition (coin : Cell) (found explicit : Bool)
  | scaleBox (coin : Cell) (explicit : Bool)
  | scale (coin : Cell) | unused
  | decimal (amount : Cell)
  | product (a b : Cell) | sum (a b : Cell)
  | mulDiv (a b c digits mode : Cell)
  | seize (a b c digits mode : Cell)
  | addQ (a b : Cell) | subQ (a b : Cell) | addI (a b : Cell)
  | key (field : Nat) (arg : Cell) | blob (key : Cell) | tuple (key : Cell)
  | field (key : Cell) | encoded (schema : Nat) (value : Cell)
  deriving DecidableEq, Repr

def Path.present (p : Path) : Cell → Bool
  | .key 37 _ => p.configured
  | .key 18 _ => p.approved
  | .key 1 _ | .key 15 _ | .key 3 _ | .key 5 _ | .key 6 _ | .key 8 _ => p.bound
  | _ => p.listed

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
  | .register => [.market,.asset,.vault,.weight,.threshold]
  | .configure => [.market,.penalty]
  | .deposit | .approve | .lock | .release => [.market,.id,.qty]
  | .withdraw => [.id,.qty]
  | .market | .penalty => [.market]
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

end SoraSwap.CodeMarginMachine
