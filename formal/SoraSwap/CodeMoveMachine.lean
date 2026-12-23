/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMoveImage

/-!
A word-level projection of the private helpers. Keep the argument
table, saved frame, fresh option record and external result disjoint.
Unknown cells cannot be used as arguments. Preserve both the order
of host publications and the packet actually presented at the write.
-/
namespace SoraSwap.CodeMoveMachine
open CodeMoveSpec (Kind Flags)
open CodeMoveBlocks (site)
open CodeMoveImage (frame)

inductive Cell where
  | missing | raw (n : Nat) | lit (index : Nat)
  | saved (reg : Nat) | top | stack (offset : Nat) | args | result | scratch
  | src | dst | token | quantity | market | whole
  | cover | options | collateral | converted | badStatus
  | index | path (field : Nat) | blob (field : Nat) | tuple (field : Nat)
  deriving DecidableEq, Repr

structure Packet where
  pc : Nat
  source : Cell
  destination : Cell
  asset : Cell
  amount : Cell
  scope : Cell
  deriving DecidableEq, Repr

inductive Event where
  | publish (word : Cell)
  | lookup (field : Nat)
  | convert
  | allocate
  | transfer (packet : Packet)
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
  stack : Nat → Cell
  scratch : Nat → Cell
  result : Cell
  events : List Event
  fresh : Bool
  prior : Bool

def State.reg (s : State) (i : Nat) := if i = 0 then Cell.raw 0 else s.bank i

def State.put (s : State) (i : Nat) (v : Cell) :=
  {s with bank := fun r => if r = i then v else s.bank r}

def State.record (s : State) (e : Event) := {s with events := e :: s.events}

def State.reply (s : State) (v : Cell) := s.put 10 v

def inputs : Kind → List Cell
  | .margin => [.market,.src,.dst,.quantity]
  | .cover | .options => [.src,.dst,.quantity]
  | .perps => [.src,.dst,.token,.whole]
  | _ => [.src,.dst,.token,.quantity]

def initial (k : Kind) : State :=
  ⟨(site k).entry,fun i => match i with
    | 10 => .args
    | 12 => .result
    | 31 => .top
    | _ => if i ∈ [1,2,3,4,5,6,7,8,9,23,24] then .saved i else .missing,
    fun _ => .missing,fun _ => .missing,.missing,[],false,false⟩

def restored (s : State) :=
  s.reg 31 = .top ∧ s.reg 10 = .result ∧ s.reg 11 = .raw 1 ∧ s.result = .raw 0 ∧
    [1,2,3,4,5,6,7,8,9,23,24].all (fun i => s.reg i == .saved i) = true

instance (s : State) : Decidable (restored s) := by unfold restored; infer_instance

def State.packet (s : State) (pc : Nat) : Packet :=
  ⟨pc,s.reg 10,s.reg 11,s.reg 12,s.reg 13,s.reg 14⟩

def read (k : Kind) (s : State) (ptr : Cell) (z : Nat) : Option Cell := do
  guard (z % 8 = 0)
  match ptr with
  | .args => (inputs k)[z/8]?
  | .stack i =>
    guard (i+z+8 ≤ frame k)
    return s.stack (i+z)
  | .scratch =>
    guard (s.fresh ∧ z < 16)
    return s.scratch z
  | .tuple idx =>
    guard (z = 8)
    match idx with
    | 33 => some .collateral
    | 46 => some .cover
    | 50 => some .options
    | _ => none
  | _ => none

def store (k : Kind) (s : State) (ptr : Cell) (z : Nat) (v : Cell) : Option State := do
  guard (z % 8 = 0 ∧ v ≠ .missing)
  match ptr with
  | .stack i =>
    guard (i+z+8 ≤ frame k)
    return {s with stack := fun j => if j = i+z then v else s.stack j}
  | .scratch =>
    guard (s.fresh ∧ z < 16)
    return {s with scratch := fun j => if j = z then v else s.scratch j}
  | .result =>
    guard (z = 0 ∧ s.result = .missing)
    return {s with result := v}
  | _ => none

def add (k : Kind) (v : Cell) (z : Nat) : Option Cell := do
  if z = 0 then return v
  match v with
  | .raw 0 =>
    guard (z < 128)
    return .raw z
  | .top =>
    guard (z + frame k = 256)
    return .stack 0
  | .stack i =>
    guard (z < 128 ∧ i+z ≤ frame k)
    if i+z = frame k then return .top
    return .stack (i+z)
  | _ => none

def nonzero : Cell → Option Bool
  | .raw x => some (decide (x ≠ 0))
  | .blob _ | .badStatus => some true
  | _ => none

end SoraSwap.CodeMoveMachine
