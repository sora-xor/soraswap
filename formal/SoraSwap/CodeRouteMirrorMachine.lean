/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRouteRecord

/-!
Interpret the router history readers. Each map lookup has two executions,
one with a present pointer and one with an absent pointer. Check the exact
read sequence on each path and join at the next column. Keep only common
registers and the selected value. No heap references cross a join.
-/
namespace SoraSwap.CodeRouteMirror
open CodeImage (File text)
open CodeFlow (fetch instruction)
open CodeValues (d x y)
open CodeQuoteIR (Shape top addr saved within)

def mirror : Shape := ⟨385,96,1,6⟩
def counter : Shape := ⟨2083,32,0,1⟩

inductive Fallback where
  | scalar (name : Nat)
  | literal (index : Nat)
  deriving DecidableEq, Repr

inductive Term where
  | scalar (name : Nat)
  | selected (name : Nat) (absent : Fallback)
  deriving DecidableEq, Repr

inductive Key where
  | scalar (name : Nat)
  | indexed (name : Nat)
  deriving DecidableEq, Repr

inductive Effect where
  | pack (tag : Nat)
  | path (name : Nat)
  | read (key : Key)
  | unpack (key : Key) (tag : Nat)
  | alloc
  | publish (literal : Nat)
  deriving DecidableEq, Repr

inductive Word where
  | unknown
  | saved (index : Nat)
  | table
  | output
  | frame (offset : Nat)
  | immediate (n : Nat)
  | literal (index : Nat)
  | published (index : Nat)
  | id
  | packed
  | path (name : Nat)
  | raw (key : Key) (present : Bool)
  | unpacked (key : Key)
  | heap
  | entry (name : Nat)
  | value (term : Term)
  deriving DecidableEq, Repr

abbrev Cells := List (Nat × Word)

structure State where
  regs : Cells
  stack : Cells
  out : Cells
  heap : Option Cells
  log : List Effect

def initial : State :=
  ⟨[(10,.table),(12,.output),(31,.frame top)] ++ saved.map (fun r => (r,.saved r)),[],[],none,[]⟩

def State.reg (s : State) (r : Nat) :=
  if r == 0 then Word.immediate 0 else (s.regs.lookup r).getD .unknown

def State.set (s : State) (r : Nat) (w : Word) := {s with regs := (r,w)::s.regs}

def State.host (s : State) (e : Effect) (w : Word) :=
  {s with regs := (10,w)::(11,.unknown)::(12,.unknown)::(13,.unknown)::
    (14,.unknown)::(15,.unknown)::s.regs, log := e::s.log}

def load (a : Shape) (s : State) (off : Nat) : Word → Option Word
  | .table => if off = 0 ∧ a.args = 1 then some .id else none
  | .frame p => if within a (addr p off) 1 then s.stack.lookup (addr p off) else none
  | .unpacked (.scalar k) => if off = 8 then some (.value (.scalar k)) else none
  | .unpacked (.indexed k) => if off = 8 then some (.entry k) else none
  | .heap => s.heap.bind (fun m => m.lookup off)
  | _ => none

def store (a : Shape) (s : State) (off : Nat) (w : Word) : Word → Option State
  | .output => do
    let .value _ := w | none
    guard (off % 8 = 0 ∧ off / 8 < a.results ∧ (s.out.lookup off).isNone)
    return {s with out := (off,w)::s.out}
  | .frame p => do
    guard (within a (addr p off) 1)
    match w with
    | .output | .saved _ | .id => pure ()
    | _ => none
    return {s with stack := (addr p off,w)::s.stack}
  | .heap => do
    let m ← s.heap
    guard ((off = 0 ∨ off = 8) ∧ (m.lookup off).isNone)
    return {s with heap := some ((off,w)::m)}
  | _ => none

def plus (v : Word) (off : Nat) :=
  if off = 0 then some v else
  match v with
  | .frame p => some (.frame (addr p off))
  | .immediate n => some (.immediate (addr n off))
  | _ => none

def ordinary (file : File) (a : Shape) (s : State) (w : Nat) : Option State := do
  let op := w >>> 24
  let r := d w
  let v := s.reg (x w)
  guard (r > 0 ∧ r < 32)
  if op = 0x31 then return ← store a s (y w) v (s.reg r)
  let z ← match op with
    | 0x30 => load a s (y w) v
    | 0x34 => some (.literal (w % 65536))
    | 0x35 => (CodeBinding.scalar file (w % 65536)).map Word.immediate
    | 0x20 => plus v (y w)
    | 0x0f =>
      match v,s.reg (y w) with
      | .raw _ b,.immediate 0 => some (.immediate (if b then 1 else 0))
      | _,_ => none
    | 0x23 =>
      match v,y w with
      | .immediate 0,1 => some (.immediate 1)
      | .immediate 1,1 => some (.immediate 0)
      | _,_ => none
    | _ => none
  return s.set r z

def service (a : Shape) (s : State) (present : Bool) (op : Nat) : Option State := do
  match op with
  | 0x10035 =>
    let .literal tag := s.reg 10 | none
    let .frame p := s.reg 11 | none
    let .immediate 1 := s.reg 12 | none
    guard (within a p 1)
    let .id ← s.stack.lookup p | none
    return s.host (.pack tag) .packed
  | 0x56 =>
    let .literal k := s.reg 10 | none
    let .packed := s.reg 11 | none
    return s.host (.path k) (.path k)
  | 0x50 =>
    match s.reg 10 with
    | .literal k => return s.host (.read (.scalar k)) (.raw (.scalar k) true)
    | .path k => return s.host (.read (.indexed k)) (.raw (.indexed k) present)
    | _ => none
  | 0x10036 =>
    let .literal tag := s.reg 10 | none
    let .raw key true := s.reg 11 | none
    return s.host (.unpack key tag) (.unpacked key)
  | 0xf0 =>
    let .immediate 16 := s.reg 10 | none
    guard s.heap.isNone
    return {s.host .alloc .heap with heap := some []}
  | 0xe0 =>
    let .literal k := s.reg 10 | none
    return {s.set 10 (.published k) with log := .publish k :: s.log}
  | _ => none

def trace (file : File) (a : Shape) (present : Bool) (stop : Nat) :
    Nat → Nat → State → Option State
  | 0,_,_ => none
  | fuel+1,i,s => do
    let t := text file
    guard (i < t.size)
    if i == stop then return s
    let w := fetch t i
    let (next,u) ← match instruction t i with
      | .next => pure (i+1,← ordinary file a s w)
      | .host op => pure (i+1,← service a s present op)
      | .jump target => pure (target,s)
      | .branch target => do
        guard (x w == 0 && (w >>> 24 == 0x40 || w >>> 24 == 0x41))
        let .immediate n := s.reg (d w) | none
        let jump := (w >>> 24 == 0x40) == (n == 0)
        pure (if jump then target else i+1,s)
      | _ => none
    trace file a present stop fuel next u

def returned (file : File) (a : Shape) (pc : Nat) (s : State) : Option (List Term) := do
  guard (decide (instruction (text file) pc = .ret ∧ s.reg 31 = .frame top ∧
    s.reg 10 = .output ∧ s.reg 11 = .immediate a.results))
  guard (saved.all (fun r => decide (s.reg r = .saved r)))
  (List.range a.results).mapM fun j => do
    let .value v ← s.out.lookup (8*j) | none
    return v

def lookup (k : Nat) : List Effect := [.pack 5,.path k,.read (.indexed k)]

/-- Exactly the configured absence error and no other host effects. -/
def guardEntry (file : File) : Option State := do
  guard (CodeQuoteMachine.allocated file mirror)
  let no ← trace file mirror false 42 50 mirror.root initial
  guard (decide (no.log.reverse = lookup 21 ++ [.publish 2] ∧
    instruction (text file) 42 = .host 4 ∧ no.reg 10 = .published 2 ∧ no.reg 11 = .immediate 14))
  guard ([12,13,14,15].all fun r => decide (no.reg r = .immediate 0))
  guard no.out.isEmpty
  let yes ← trace file mirror true 416 50 mirror.root initial
  guard (decide (yes.log.reverse = lookup 21))
  guard yes.out.isEmpty
  return {yes with log := []}

structure Column where
  start : Nat
  stop : Nat
  target : Nat
  name : Nat
  schema : Nat
  deriving DecidableEq, Repr

def columns : List Column := [
  ⟨416,453,9,21,1⟩,⟨453,484,8,22,5⟩,⟨484,515,7,23,24⟩,
  ⟨515,546,6,25,24⟩,⟨546,577,5,26,24⟩,⟨577,608,15,27,5⟩]

def operations (c : Column) (exists_ : Bool) : List Effect :=
  lookup c.name ++ (if exists_ then [.unpack (.indexed c.name) c.schema] else []) ++
    [.alloc] ++ (if c.name = 21 then [.read (.scalar 0),.unpack (.scalar 0) 1] else [])

/-- Discard branch-local scratch and all references to the option buffer. -/
def common (yes no : State) : Cells :=
  (List.range 32).filterMap fun r =>
    match yes.reg r with
    | .heap | .unknown | .raw .. | .unpacked .. | .entry .. => none
    | w => if w = no.reg r then some (r,w) else none

def column (file : File) (s : State) (c : Column) : Option State := do
  let yes ← trace file mirror true c.stop 50 c.start s
  let no ← trace file mirror false c.stop 50 c.start s
  guard (decide (yes.log.reverse = operations c true ∧ no.log.reverse = operations c false))
  guard (decide (yes.stack = no.stack ∧ yes.reg c.target = .entry c.name))
  guard (yes.out.isEmpty && no.out.isEmpty)
  let fallback ← match no.reg c.target with
    | .literal k => some (Fallback.literal k)
    | .value (.scalar k) => some (.scalar k)
    | _ => none
  let joined : State := ⟨common yes no,yes.stack,[],none,[]⟩
  return joined.set c.target (.value (.selected c.name fallback))

def extract (file : File) : Option (List Term) := do
  let s ← columns.foldlM (column file) (← guardEntry file)
  let out ← trace file mirror true 627 24 608 s
  guard out.log.isEmpty
  returned file mirror 627 out

def extractHead (file : File) : Option (List Term) := do
  guard (CodeQuoteMachine.allocated file counter)
  let out ← trace file counter true 2100 20 counter.root initial
  guard (decide (out.log.reverse = [.read (.scalar 19),.unpack (.scalar 19) 5]))
  returned file counter 2100 out

def expected : List Term := [
  .selected 21 (.scalar 0),.selected 22 (.literal 6),.selected 23 (.literal 29),
  .selected 25 (.literal 29),.selected 26 (.literal 29),.selected 27 (.literal 6)]

end SoraSwap.CodeRouteMirror
