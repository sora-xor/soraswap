/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmImage

/-! One symbolic frame at a time. Internal calls record the destination,
argument vector and result slot. The caller's continuation uses only
that result and preserved registers. -/
namespace SoraSwap.CodeFarmMachine
open CodeFarmBlocks

inductive Frame where
  | root (action : Action)
  | accrue | owner | carry | checked | move | advance
  deriving DecidableEq, Repr

def Frame.entry : Frame → Nat
  | .root a => a.entry
  | .accrue => 1
  | .owner => 519
  | .carry => 619
  | .checked => 700
  | .move => 1602
  | .advance => 2117

def Frame.width : Frame → Nat
  | .root a => a.width
  | _ => 1

inductive Accrual where
  | empty | simple (earned : Bool)
  | fractional (remainder positive sole : Bool)
  deriving DecidableEq, Repr

inductive Advance where
  | rewind | same | empty | idle | unfunded | emit (cap positive : Bool)
  deriving DecidableEq, Repr

inductive Path where
  | accrue (stored : Bool) (a : Accrual)
  | owner (valid : Option Bool)
  | carry (remainder : Option Bool)
  | checked (ok : Bool)
  | move (self : Option Bool)
  | advance (a : Advance)
  | claim (paid : Option (Bool × Bool))
  | config | state | fund (positive : Bool) | initFarm | main
  | mirror (bound : Bool) | debt (stored : Option Bool)
  | stake (fresh : Option Bool) | sync | unstake (enough : Option Bool)
  deriving DecidableEq, Repr

def Path.frame : Path → Frame
  | .accrue _ _ => .accrue
  | .owner _ => .owner
  | .carry _ => .carry
  | .checked _ => .checked
  | .move _ => .move
  | .advance _ => .advance
  | .claim _ => .root .claim
  | .config => .root .config
  | .state => .root .state
  | .fund _ => .root .fund
  | .initFarm => .root .initFarm
  | .main => .root .main
  | .mirror _ => .root .mirror
  | .debt _ => .root .debt
  | .stake _ => .root .stake
  | .sync => .root .sync
  | .unstake _ => .root .unstake

inductive Cell where
  | missing | raw (n : Nat) | lit (index : Nat)
  | saved (reg : Nat) | ptr (offset : Nat)
  | id | qty | authority | stakeAsset | reward | vault | rate | src | dst | asset
  | amount | staker | blockNumber | height | converted | out (site : Nat)
  | unary (op : Nat) (arg : Cell)
  | binary (op : Nat) (a b : Cell)
  | div (op : Nat) (a b digits mode : Cell)
  | mulDiv (op : Nat) (a b c digits mode : Cell)
  | definition (coin : Cell) (found explicit : Bool)
  | scaleBox (coin : Cell) (explicit : Bool)
  | scale (coin : Cell) | unused
  | key (field : Nat) (arg : Cell) | blob (key : Cell) | tuple (key : Cell)
  | field (key : Cell) | encoded (schema : Nat) (value : Cell)
  deriving DecidableEq, Repr

def Path.present (p : Path) : Cell → Bool
  | .key i _ =>
    match p with
    | .stake (some true) => false
    | .mirror b => b
    | .debt b => if i = 6 then b.getD false else b.isSome
    | .owner b => b.isSome
    | .accrue b _ => i != 6 || b
    | _ => true
  | _ => true

inductive Event where
  | publish (word : Cell)
  | lookup (path : Cell)
  | definition (coin : Cell)
  | explicit (coin : Cell)
  | call (pc : Nat) (callee : Frame) (args : List Cell)
  | convert (value : Cell)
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
  | .root .initFarm => [.stakeAsset,.reward,.vault,.rate]
  | .root .fund | .carry => [.qty]
  | .root .stake | .root .unstake => [.id,.qty]
  | .root .claim | .root .debt | .root .mirror | .accrue => [.id]
  | .owner => [.id,.staker]
  | .checked => [.amount]
  | .move => [.src,.dst,.asset,.qty]
  | .advance => [.height]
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

end SoraSwap.CodeFarmMachine
