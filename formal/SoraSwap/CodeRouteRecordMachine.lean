/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRouteRecordABI

/-!
The straight-line record_swap_history helper. Follow every word between
allocation and return. Keep the argument table, callee frame, caller's
result, unpacked state and fresh event buffer disjoint. Every host call,
including intermediate encodings and map paths, contributes to the trace.
-/
namespace SoraSwap.CodeRouteRecord
open CodeImage (File text)
open CodeFlow (fetch instruction)
open CodeValues (d x y)
open CodeQuoteIR (addr top saved within)

inductive Source where
  | arg (index : Nat)
  | field (name : Nat)
  | increment (name : Nat)
  | height
  deriving DecidableEq, Repr

structure Packed where
  schema : Nat
  value : Source
  deriving DecidableEq, Repr

structure Path where
  name : Nat
  key : Option Packed
  deriving DecidableEq, Repr

inductive Effect where
  | read (pc name : Nat)
  | unpack (pc name schema : Nat)
  | addOne (pc name literal : Nat)
  | pack (pc : Nat) (word : Packed)
  | path (pc : Nat) (key : Path)
  | save (pc : Nat) (dest : Path) (word : Packed)
  | block (pc : Nat)
  | convert (pc : Nat)
  | allocate (pc bytes : Nat)
  | emit (pc ordinal : Nat) (args : List Source)
  deriving DecidableEq, Repr

inductive Word where
  | saved (index : Nat)
  | table
  | output
  | frame (offset : Nat)
  | immediate (n : Nat)
  | literal (index : Nat)
  | raw (name : Nat)
  | unpack (name : Nat)
  | block
  | heap
  | emitted
  | value (source : Source)
  | packed (word : Packed)
  | path (dest : Path)
  deriving DecidableEq, Repr

abbrev Cells := List (Nat × Word)

structure State where
  regs : Cells
  stack : Cells
  out : Option Word
  heap : Option Cells

def initial : State :=
  ⟨[(10,.table),(12,.output),(31,.frame top)] ++ saved.map (fun r => (r,.saved r)),[],none,none⟩

def State.reg (s : State) (r : Nat) :=
  if r == 0 then some (Word.immediate 0) else s.regs.lookup r

def State.host (s : State) (result : Option Word) :=
  let preserved := s.regs.filter fun x => x.1 < 10 || 15 < x.1
  { s with regs := match result with | some w => (10,w)::preserved | none => preserved }

def load (s : State) (off : Nat) : Word → Option Word
  | .table => if off % 8 = 0 ∧ off / 8 < shape.args then some (.value (.arg (off/8))) else none
  | .frame a => if within shape (addr a off) 1 then s.stack.lookup (addr a off) else none
  | .unpack name => if off = 8 then some (.value (.field name)) else none
  | _ => none

def store (s : State) (off : Nat) (w : Word) : Word → Option State
  | .output => if off = 0 ∧ s.out.isNone then some { s with out := some w } else none
  | .frame a =>
    if within shape (addr a off) 1 then some { s with stack := (addr a off,w)::s.stack } else none
  | .heap => do
    let m ← s.heap
    guard (off % 8 = 0 ∧ off < 40 ∧ (m.lookup off).isNone)
    return { s with heap := some ((off,w)::m) }
  | _ => none

def plus (a : Word) (off : Nat) : Option Word :=
  if off == 0 then some a else
  match a with
  | .frame base => some (.frame (addr base off))
  | .immediate n => some (.immediate (addr n off))
  | _ => none

def ordinary (file : File) (s : State) (w : Nat) : Option State := do
  let op := w >>> 24
  let dst := d w
  guard (dst > 0 ∧ dst < 32)
  if op = 0x31 then return ← store s (y w) (← s.reg (x w)) (← s.reg dst)
  let value ← match op with
    | 0x30 => load s (y w) (← s.reg (x w))
    | 0x34 => some (.literal (w % 65536))
    | 0x35 => (CodeBinding.scalar file (w % 65536)).map Word.immediate
    | 0x20 => plus (← s.reg (x w)) (y w)
    | _ => none
  return { s with regs := (dst,value)::s.regs }

def service (s : State) (i op : Nat) : Option (Effect × State) := do
  match op with
  | 0x50 =>
    let .literal name ← s.reg 10 | none
    return (.read i name,s.host (some (.raw name)))
  | 0x10036 =>
    let .literal tag ← s.reg 10 | none
    let .raw name ← s.reg 11 | none
    return (.unpack i name tag,s.host (some (.unpack name)))
  | 0x10105 =>
    let .value (.field name) ← s.reg 10 | none
    let .literal 9 ← s.reg 11 | none
    guard ([12,13,14].all fun r => decide (s.reg r = some (.immediate 0)))
    return (.addOne i name 9,s.host (some (.value (.increment name))))
  | 0x10035 =>
    let .literal tag ← s.reg 10 | none
    let .frame base ← s.reg 11 | none
    let .immediate 1 ← s.reg 12 | none
    guard (within shape base 1)
    let .value v ← s.stack.lookup base | none
    let p : Packed := ⟨tag,v⟩
    return (.pack i p,s.host (some (.packed p)))
  | 0x56 =>
    let .literal name ← s.reg 10 | none
    let .packed k ← s.reg 11 | none
    let path : Path := ⟨name,some k⟩
    return (.path i path,s.host (some (.path path)))
  | 0x51 =>
    let .packed value ← s.reg 11 | none
    let dest ← match ← s.reg 10 with
      | .literal name => some (Path.mk name none)
      | .path p => some p
      | _ => none
    return (.save i dest value,s.host none)
  | 0x10021 => return (.block i,s.host (some .block))
  | 0x10101 =>
    let .block ← s.reg 10 | none
    return (.convert i,s.host (some (.value .height)))
  | 0xf0 =>
    let .immediate 40 ← s.reg 10 | none
    guard s.heap.isNone
    return (.allocate i 40,{ s.host (some .heap) with heap := some [] })
  | 0xaa =>
    let .immediate ordinal ← s.reg 10 | none
    let .heap ← s.reg 11 | none
    let .immediate 5 ← s.reg 12 | none
    let m ← s.heap
    let args ← (List.range 5).mapM fun j => do
      let .value v ← m.lookup (8*j) | none
      return v
    return (.emit i ordinal args,s.host (some .emitted))
  | _ => none

def restored (s : State) :=
  decide (s.reg 31 = some (.frame top) ∧ s.reg 10 = some .output ∧
    s.reg 11 = some (.immediate 1) ∧ s.out = some (.immediate 0)) &&
    saved.all (fun r => decide (s.reg r = some (.saved r)))

def trace (file : File) : Nat → Nat → State → Option (List Effect)
  | 0,_,_ => none
  | fuel+1,i,s => do
    let t := text file
    guard (i < t.size)
    match instruction t i with
    | .next => trace file fuel (i+1) (← ordinary file s (fetch t i))
    | .host op =>
      let (event,next) ← service s i op
      return event :: (← trace file fuel (i+1) next)
    | .ret =>
      guard (fuel == 0 && restored s)
      return []
    | _ => none

def extract (file : File) : Option (List Effect) := do
  guard (CodeQuoteMachine.allocated file shape)
  trace file (1444 - shape.root) shape.root initial

def nextID := Source.increment 19

def item (pc name tag : Nat) (src : Source) : List Effect :=
  let id : Packed := ⟨5,nextID⟩
  let path : Path := ⟨name,some id⟩
  let value : Packed := ⟨tag,src⟩
  [.pack (pc-12) id,.path (pc-9) path,.pack (pc-3) value,.save pc path value]

def expected : List Effect :=
  [.read 1286 19,.unpack 1289 19 5,.addOne 1296 19 9,
   .pack 1302 ⟨5,nextID⟩,.save 1305 ⟨19,none⟩ ⟨5,nextID⟩] ++
  item 1322 21 1 (.arg 0) ++ item 1339 22 5 (.arg 1) ++
  item 1356 23 24 (.arg 2) ++ item 1373 25 24 (.arg 3) ++ item 1390 26 24 (.arg 4) ++
  [.block 1391,.convert 1394] ++ item 1412 27 5 .height ++
  [.allocate 1416 40,.emit 1427 0 [nextID,.arg 2,.arg 3,.arg 4,.arg 1]]

end SoraSwap.CodeRouteRecord
