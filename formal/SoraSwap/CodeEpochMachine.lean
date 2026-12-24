/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochBlocks

/-! One symbolic frame at a time. Internal calls record the destination,
argument vector and result slot. The caller's continuation uses only
that result and preserved registers. -/
namespace SoraSwap.CodeEpochMachine
open CodeEpochBlocks

inductive Frame where
  | root (action : Action)
  | active | running | existsOrder | assetScale | unit | capacity | status | filled | lot
  | move | amount | crosses | orderEpoch | orderOwner | price | tickPrice | whole
  | closing | record | archive | distance | totals | triggerName
  deriving DecidableEq, Repr

def Frame.entry : Frame → Nat
  | .root a => a.entry
  | .active => 1
  | .running => 38
  | .existsOrder => 69
  | .assetScale => 160
  | .unit => 205
  | .capacity => 663
  | .status => 2275
  | .filled => 2379
  | .lot => 2761
  | .move => 2842
  | .amount => 2986
  | .crosses => 1967
  | .orderEpoch => 3041
  | .orderOwner => 3104
  | .price => 3763
  | .tickPrice => 5600
  | .whole => 5972
  | .closing => 851
  | .record => 750
  | .archive => 3555
  | .distance => 3727
  | .totals => 5624
  | .triggerName => 1521

def Frame.width : Frame → Nat
  | .root a => a.width
  | .totals => 3
  | _ => 1

inductive Cell where
  | missing | raw (n : Nat) | lit (index : Nat)
  | saved (reg : Nat) | ptr (offset : Nat)
  | parameter (index : Nat)
  | id | qty | authority | side | limit | tick | digits | lot | matched | total
  | src | dst | asset | epoch | baseScale | quoteScale | blockNumber | height
  | out (site : Nat) | part (site index : Nat) | member (key : Cell)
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

inductive Event where
  | publish (word : Cell)
  | lookup (path : Cell)
  | definition (coin : Cell)
  | explicit (coin : Cell)
  | call (pc : Nat) (callee : Frame) (args : List Cell)
  | test (pc op : Nat) (left right : Cell)
  | payment (pc op : Nat) (args : List Cell)
  | write (path value : Cell)
  | trigger (pc : Nat) (name enabled : Cell)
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
  | .root .submit => [.id,.side,.qty,.limit]
  | .root .cancel | .root .settle | .root .order => [.id]
  | .root .configure => (List.range 7).map Cell.parameter
  | .root .initEpoch => (List.range 4).map Cell.parameter
  | .root .. | .active | .running | .archive | .triggerName => []
  | .orderOwner | .orderEpoch | .existsOrder | .amount => [.id]
  | .move => [.src,.dst,.asset,.qty]
  | .status => [.epoch]
  | .assetScale => [.asset]
  | .unit => [.digits]
  | .capacity => [.id,.side,.tick,.digits,.lot]
  | .filled => [.qty,.matched,.total,.digits]
  | .lot => [.tick,.baseScale,.quoteScale]
  | .crosses => [.id,.tick]
  | .price => [.qty,.tick,.digits]
  | .tickPrice => [.tick]
  | .whole => [.qty,.lot]
  | .closing => [.parameter 0]
  | .distance => (List.range 2).map Cell.parameter
  | .totals => (List.range 3).map Cell.parameter
  | .record => (List.range 5).map Cell.parameter

def saved := [1,2,3,4,5,6,7,8,9,23,24]

def initial (a : Frame) : State :=
  ⟨a.entry,fun i => match i with
    | 10 => if (inputs a).isEmpty then .raw 0 else .ptr 640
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

def shift (i : Nat) (y : Int) : Option Nat := do
  let j := (i : Int) + y
  guard (0 ≤ j ∧ j < 18446744073709551616)
  return j.toNat

def writable (s : State) (i : Nat) :=
  (64 ≤ i ∧ i < 512) ∨ (704 ≤ i ∧ i < 704 + 8*11) ∨ (832 ≤ i ∧ i < s.next)

instance (s : State) (i : Nat) : Decidable (writable s i) := by unfold writable; infer_instance

def store (s : State) (base : Cell) (y : Nat) (v : Cell) : Option State := do
  let .ptr a := base | none
  let i := a + y
  guard (i % 8 = 0 ∧ writable s i ∧ v ≠ .missing)
  return {s with mem := fun j => if j = i then v else s.mem j}

def read (s : State) (base : Cell) (y : Nat) : Option Cell := do
  guard (y % 8 = 0)
  match base with
  | .ptr a =>
    let i := a + y
    guard (i % 8 = 0 ∧ (writable s i ∨ (640 ≤ i ∧ i < 704)))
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
  | .member i =>
    guard (y = 0)
    return .field i
  | .tuple i =>
    guard (y = 8)
    return .field i
  | _ => none

end SoraSwap.CodeEpochMachine
