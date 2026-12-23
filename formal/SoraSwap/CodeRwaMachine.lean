/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaImage

/-!
Symbolic paths through the six RwaMarket writers. Outcomes select
comparison results and missing fields. Scalars, caller, subject,
return cells and storage keys remain distinct throughout the run.
-/
namespace SoraSwap.CodeRwaMachine
open CodeRwaBlocks

inductive Issue where
  | taken | price | supply | ok
  deriving DecidableEq, Repr

inductive Report where
  | missing | controller | price | low | high | noReserve | short | ok
  deriving DecidableEq, Repr

inductive Window where
  | missing | controller | low | high | ok
  deriving DecidableEq, Repr

inductive Request where
  | missing | inactive | duplicate | zero | noReserve | depleted | short
  | noShare | noNav | noPrice | noDefinition
  | dust (scale : Bool) | ok (scale configured : Bool)
  deriving DecidableEq, Repr

inductive Settle where
  | missing | unbound | noMarket | controller | closed | expired | noReserve
  | depleted | short | noNav | noShare | noPayout | ok
  deriving DecidableEq, Repr

inductive Cancel where
  | missing | unbound | closed | owner | noShare | noUnits | noReserve | short | ok
  deriving DecidableEq, Repr

inductive Path where
  | issue (i : Issue)
  | report (r : Report)
  | window (w : Window)
  | request (r : Request)
  | settle (s : Settle)
  | cancel (c : Cancel)
  deriving DecidableEq, Repr

def Path.action : Path → Action
  | .issue _ => .issue
  | .report _ => .report
  | .window _ => .window
  | .request _ => .request
  | .settle _ => .settle
  | .cancel _ => .cancel

def Path.scale : Path → Bool
  | .request (.dust b) | .request (.ok b _) => b
  | _ => false

def Path.present (p : Path) (i : Nat) : Bool :=
  match i with
  | 2 => if p.action = .issue then p == .issue .taken else
      p != .report .missing && p != .window .missing && p != .request .missing && p != .settle .noMarket
  | 13 => if p.action = .request then p == .request .duplicate else
      p != .settle .missing && p != .cancel .missing
  | 14 => p != .cancel .noShare && p != .settle .noShare
  | 16 => p != .cancel .noUnits
  | 18 => p != .request .noReserve && p != .report .noReserve &&
      p != .settle .noReserve && p != .cancel .noReserve
  | 24 => p != .request .noShare
  | 25 => p != .request .noNav && p != .settle .noNav
  | 26 => p != .request .noPrice
  | 30 => p != .settle .unbound && p != .cancel .unbound
  | 31 => p != .settle .noPayout
  | 46 => p == .request (.ok p.scale true)
  | _ => true

inductive Cell where
  | missing | raw (n : Nat) | lit (index : Nat)
  | saved (reg : Nat) | ret (pc : Nat) | ptr (offset : Nat)
  | market | rid | qty | authority | subject | height | slot
  | share | nav | price | total | status | period
  | definition | scaleBox | scale | unused
  | key (field : Nat) (arg : Cell) | blob (field : Nat) | tuple (field : Nat)
  | field (index : Nat) | encoded (schema : Nat) (value : Cell)
  | payout (scale : Cell) | calc (op : Nat) (left right : Cell)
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
  | returned (value : Cell)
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
  | .issue => [.market,.share,.nav,.price,.total]
  | .report => [.market,.price,.total,.status]
  | .window => [.market,.period]
  | .request => [.market,.rid,.qty]
  | .settle | .cancel => [.rid]

def saved := [1,2,3,4,5,6,7,8,9,23,24]

def initial (a : Action) : State :=
  ⟨a.entry,fun i => match i with
    | 10 => .ptr 640
    | 11 => .raw (inputs a).length
    | 12 => .ptr 704
    | 13 => .raw 1
    | 31 => .ptr 512
    | _ => if i ∈ saved then .saved i else .missing,
    fun i => if 640 ≤ i ∧ i < 680 then (inputs a)[(i-640)/8]?.getD .missing else .missing,
    768,[]⟩

def restored (s : State) :=
  s.reg 31 = .ptr 512 ∧ s.reg 10 = .ptr 704 ∧ s.reg 11 = .raw 1 ∧ s.mem 704 ≠ .missing ∧
    saved.all (fun i => s.reg i == .saved i) = true

instance (s : State) : Decidable (restored s) := by unfold restored; infer_instance

def offset (i y : Nat) := if y < 128 then i+y else i+y-256

def writable (s : State) (i : Nat) :=
  (176 ≤ i ∧ i < 512) ∨ i = 704 ∨ (768 ≤ i ∧ i < s.next)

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
    guard (writable s i ∨ (640 ≤ i ∧ i < 680))
    guard (s.mem i ≠ .missing)
    return s.mem i
  | .tuple i =>
    guard (y = 8)
    return .field i
  | .definition =>
    guard (y ≤ 56)
    if y = 0 then return .raw (p != .request .noDefinition).toNat
    if y = 48 then return .scaleBox
    return .unused
  | .scaleBox =>
    if y = 0 then return .raw p.scale.toNat
    guard (y = 8 ∧ p.scale = true)
    return .scale
  | _ => none

end SoraSwap.CodeRwaMachine
