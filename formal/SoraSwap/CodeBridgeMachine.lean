/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBridgeImage

/-!
Responses used along a public bridge call. A presence bit identifies
the stored rather than the default value. Routes, account recipients,
remote names and replay identifiers are different symbols.
-/
namespace SoraSwap.CodeBridgeMachine
open CodeBridgeBlocks

inductive Listing where
  | disabled | duplicate | domain | low | high | treasury | free | paid
  deriving DecidableEq, Repr

inductive Denial where
  | key | owner | disabled (stored : Bool) | paused
  deriving DecidableEq, Repr

inductive Lock where
  | duplicate | zero
  | self (nonce home : Bool)
  | moved (nonce home held : Bool)
  | burned (nonce : Bool)
  deriving DecidableEq, Repr

inductive Credit where
  | zero | used
  | short (seen home held : Bool)
  | vault (seen home : Bool)
  | released (seen home : Bool)
  | minted (seen : Bool)
  deriving DecidableEq, Repr

inductive Path where
  | register (p : Listing)
  | unauthorized
  | denied (inbound : Bool) (p : Denial)
  | lock (paused : Bool) (p : Lock)
  | finalize (paused : Bool) (p : Credit)
  deriving DecidableEq, Repr

def Path.action : Path → Action
  | .register _ => .register
  | .denied false _ | .lock .. => .lock
  | _ => .finalize

def Path.home : Path → Bool
  | .lock _ (.self _ b) | .lock _ (.moved _ b _) | .finalize _ (.short _ b _)
  | .finalize _ (.vault _ b) | .finalize _ (.released _ b) => b
  | _ => true

def Path.held : Path → Bool
  | .lock _ (.moved _ _ b) | .finalize _ (.short _ _ b) => b
  | _ => true

def Path.paused : Path → Bool
  | .lock b _ | .finalize b _ => b
  | _ => true

def Path.nonce : Path → Bool
  | .lock _ (.self b _) | .lock _ (.moved b _ _) | .lock _ (.burned b) => b
  | _ => true

def Path.seen : Path → Bool
  | .finalize _ (.short b _ _) | .finalize _ (.vault b _)
  | .finalize _ (.released b _) | .finalize _ (.minted b) => b
  | _ => true

def Path.present (p : Path) : Nat → Bool
  | 4 => p != .denied true .key && p != .denied false .key
  | 27 => p != .denied true .owner && p != .denied false .owner
  | 17 => p != .denied true (.disabled false) && p != .denied false (.disabled false)
  | 22 => p.action != .register || p == .register .duplicate
  | 32 => p.paused
  | 33 => p.home
  | 34 => p.held
  | 40 => p.seen
  | 47 => p == .lock p.paused .duplicate
  | 48 => p.nonce
  | _ => true

inductive Cell where
  | missing | raw (n : Nat) | lit (index : Nat)
  | saved (reg : Nat) | ret (pc : Nat) | ptr (offset : Nat)
  | route | id | remote | recipient | qty | authority
  | assetKey | asset | domain | decimals
  | key (field : Nat) (arg : Cell) | blob (field : Nat) | tuple (field : Nat)
  | field (index : Nat) | encoded (schema : Nat) (value : Cell)
  | calc (op : Nat) (left right : Cell)
  deriving DecidableEq, Repr

inductive Event where
  | publish (word : Cell)
  | lookup (path : Cell)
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
  | .register => [.assetKey,.asset,.domain,.decimals]
  | .lock => [.route,.id,.remote,.qty]
  | .finalize => [.route,.id,.recipient,.qty]

def saved := [1,2,3,4,5,6,7,8,9,23,24]

def initial (a : Action) : State :=
  ⟨a.entry,fun i => match i with
    | 10 => .ptr 640
    | 11 => .raw (inputs a).length
    | 12 => .ptr 704
    | 13 => .raw 1
    | 31 => .ptr 512
    | _ => if i ∈ saved then .saved i else .missing,
    fun i => if 640 ≤ i ∧ i < 672 then (inputs a)[(i-640)/8]?.getD .missing else .missing,
    768,[]⟩

def restored (s : State) :=
  s.reg 31 = .ptr 512 ∧ s.reg 10 = .ptr 704 ∧ s.reg 11 = .raw 1 ∧ s.mem 704 ≠ .missing ∧
    saved.all (fun i => s.reg i == .saved i) = true

instance (s : State) : Decidable (restored s) := by unfold restored; infer_instance

def offset (i y : Nat) := if y < 128 then i+y else i+y-256

def writable (s : State) (i : Nat) :=
  (128 ≤ i ∧ i < 512) ∨ i = 704 ∨ (768 ≤ i ∧ i < s.next)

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
    guard (writable s i ∨ (640 ≤ i ∧ i < 672))
    guard (s.mem i ≠ .missing)
    return s.mem i
  | .tuple i =>
    guard (y = 8)
    return .field i
  | _ => none

end SoraSwap.CodeBridgeMachine
