/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRouteMirror
import SoraSwap.BinPrice

/-!
The router inlines bin_price in quote_bin. Decode from PC 815 to the
loop at 889, from that header to the next header or exit, and from
the exit at 1004 to the continuation at 1017. These three fragments
communicate only through explicitly named registers and slots. The
reader follows both arms of every comparison, including abort paths.
-/
namespace SoraSwap.CodeBinPrice
open CodeImage (File text)
open CodeFlow (fetch instruction)
open CodeValues (d x y)

def shape : CodeQuoteIR.Shape := ⟨688,240,10,1⟩

def signature (f : File) :=
  CodeRouteRecord.callable f shape
    [[5,2],[5,2],[5,2],[5,0],[5,0],[5,0],[5,0],[5,2],[5,2],[5,2]] [[5,2]] &&
  CodeQuoteMachine.allocated f shape

def numbers : List (Nat × NumericScalar.Scalar) := [
  (6,⟨.integer,0,0⟩),(8,⟨.integer,28,0⟩),(9,⟨.integer,1,0⟩),
  (36,⟨.decimal,1,0⟩),(37,⟨.integer,100_000,0⟩),(38,⟨.integer,-200_000,0⟩),
  (39,⟨.integer,200_000,0⟩),(40,⟨.decimal,1_000_000,0⟩),(41,⟨.integer,18,0⟩),
  (42,⟨.integer,2,0⟩),(43,⟨.decimal,20_000,0⟩)]

inductive I where
  | lit (v : Int)
  | id | step | count | remaining
  | add (a b : I)
  | sub (a b : I)
  | half | parity
  deriving DecidableEq, Repr

inductive D where
  | lit (units : Nat)
  | factor | power
  | cast (a : I)
  | add (a b : D)
  | exactDiv (a b : D)
  | multiply (a b : D)
  | reciprocal (a : D)
  deriving DecidableEq, Repr

inductive Test where
  | eq (a b : I) | lt (a b : I) | le (a b : I) | gt (a b : I) | ge (a b : I)
  | atMost (a b : D)
  deriving DecidableEq, Repr

inductive Program where
  | abort (code : Nat)
  | branch (test : Test) (yes no : Program)
  | again (counter exponent : I) (base acc : D)
  | complete (exponent : I) (acc : D)
  | result (price : D)
  deriving DecidableEq, Repr

structure Code where
  start : Program
  body : Program
  finish : Program
  deriving DecidableEq, Repr

inductive Word where
  | imm (v : Nat)
  | integer (e : I)
  | decimal (e : D)
  | flag (test : Test) (inverted : Bool)
  | table | publishedTable | publishedStep
  deriving DecidableEq, Repr

def literal (k : Nat) : Option Word := do
  if k = 2 then return .table
  match ← numbers.lookup k with
  | ⟨.integer,v,0⟩ => return .integer (.lit v)
  | ⟨.decimal,.ofNat n,0⟩ => return .decimal (.lit n)
  | _ => none

abbrev Cells := List (Nat × Word)

structure State where
  regs : Cells
  stack : Cells
  calls : List (Nat × Nat) := []

def State.reg (s : State) (r : Nat) :=
  if r == 0 then some (Word.imm 0) else s.regs.lookup r

def State.set (s : State) (r : Nat) (v : Word) :=
  { s with regs := (r,v)::s.regs }

def State.int (s : State) (r : Nat) : Option I := do
  let .integer a ← s.reg r | none
  return a

def State.dec (s : State) (r : Nat) : Option D := do
  let .decimal a ← s.reg r | none
  return a

def State.power (s : State) : Option D := do
  let .decimal p ← s.stack.lookup 112 | none
  return p

def State.zeros (s : State) (rs : List Nat) :=
  rs.all fun r => decide (s.reg r = some (.imm 0))

def writable := [2,3,4,5,8,9,10,11,12,13,14,15,18,19,23,24,27,29]

def ordinary (s : State) (w : Nat) : Option State := do
  let op := w >>> 24
  if op = 0x31 then
    guard (d w = 31 ∧ (y w = 112 ∨ y w = 120))
    return { s with stack := (y w,← s.reg (x w))::s.stack }
  guard (writable.contains (d w))
  let value ← match op with
    | 0x30 => do
      guard (x w = 31)
      s.stack.lookup (y w)
    | 0x34 => literal (w % 65536)
    | 0x20 => do
      if y w = 0 then s.reg (x w)
      else
        guard (x w = 0 ∧ y w < 128)
        some (Word.imm (y w))
    | 0x23 => do
      guard (y w = 1)
      let .flag t rev ← s.reg (x w) | none
      some (Word.flag t (!rev))
    | _ => none
  return s.set (d w) value

/-- Numeric trap mode is zero. The remainder and quotient instructions
    are specialized only after matching the loop exponent and divisor.
    For rounded decimal operations the scale operand is a typed integer
    and the rounding tag is an immediate. -/
def numeric (s : State) (op : Nat) : Option Word := do
  match op with
  | 0x10105 | 0x10106 =>
    guard (s.zeros [12,13,14])
    let a ← s.int 10
    let b ← s.int 11
    return .integer (if op = 0x10105 then .add a b else .sub a b)
  | 0x10108 | 0x10109 =>
    guard (s.zeros [12,13,14])
    let .remaining ← s.int 10 | none
    let .lit 2 ← s.int 11 | none
    return .integer (if op = 0x10108 then .half else .parity)
  | 0x1010a => return .flag (.eq (← s.int 10) (← s.int 11)) false
  | 0x1010c => return .flag (.lt (← s.int 10) (← s.int 11)) false
  | 0x1010d => return .flag (.le (← s.int 10) (← s.int 11)) false
  | 0x1010e => return .flag (.gt (← s.int 10) (← s.int 11)) false
  | 0x1010f => return .flag (.ge (← s.int 10) (← s.int 11)) false
  | 0x10120 =>
    let .publishedStep ← s.reg 10 | none
    guard (s.zeros [11,12,13,14])
    return .decimal (.cast .step)
  | 0x10122 | 0x10125 =>
    guard (s.zeros [12,13,14])
    let a ← s.dec 10
    let b ← s.dec 11
    return .decimal (if op = 0x10122 then .add a b else .exactDiv a b)
  | 0x10126 =>
    let .lit 1 ← s.dec 10 | none
    let .lit 28 ← s.int 12 | none
    let .imm 2 ← s.reg 13 | none
    guard (s.zeros [14])
    return .decimal (.reciprocal (← s.dec 11))
  | 0x1012a => return .flag (.atMost (← s.dec 10) (← s.dec 11)) false
  | 0x10130 =>
    let .lit 1 ← s.dec 12 | none
    let .lit 28 ← s.int 13 | none
    let .imm 2 ← s.reg 14 | none
    guard (s.zeros [15])
    return .decimal (.multiply (← s.dec 10) (← s.dec 11))
  | _ => none

/-- Publication preserves the abort code. Numeric operations can
    overwrite r11 (status), but preserve r12–14 across ADD and DIV_EXACT. -/
def service (s : State) (op : Nat) : Option State := do
  if op = 0xe0 then
    match ← s.reg 10 with
    | .table => return s.set 10 .publishedTable
    | .integer .step => return s.set 10 .publishedStep
    | _ => none
  let a ← numeric s op
  return { s with regs := (10,a)::s.regs.filter (fun r => r.1 != 10 && r.1 != 11) }

/-- Check every intervening host instruction, including any whose
    result might have been overwritten. Histories are newest first,
    reset at a conditional branch. A back edge always carries the
    counter addition. The initial edge subtracts only for negative IDs. -/
def segment (s : State) (pc : Nat) :=
  let calls := s.calls
  match pc with
  | 42 => calls == [(37,0xe0)]
  | 821 => calls == [(817,0x1010e)]
  | 831 => calls == [(827,0x1010d)]
  | 841 => calls == [(837,0x1010f)]
  | 851 => calls == [(847,0x1010d)]
  | 875 => calls == [(874,0x1010c),(870,0x10125),(868,0x10122),(862,0x10120),(857,0xe0)]
  | 889 => calls.isEmpty || calls == [(882,0x10106)] || calls == [(967,0x10105)]
  | 892 => calls == [(891,0x1010c)]
  | 897 => calls == [(896,0x1010a)]
  | 907 => calls == [(906,0x1010a),(904,0x10109)]
  | 924 => calls == [(920,0x1012a),(916,0x10130)]
  | 940 => calls == [(939,0x1010e),(934,0x10108)]
  | 957 => calls == [(953,0x1012a),(949,0x10130)]
  | 1004 => calls.isEmpty
  | 1007 => calls == [(1006,0x1010c)]
  | 1017 => calls.isEmpty || calls == [(1015,0x10126)]
  | _ => false

def fragment (t : CodeFlow.Text) : Nat → Nat → State → Bool → Option Program
  | 0, _, _, _ => none
  | fuel+1, pc, s, first => do
    guard (pc < t.size)
    if !first && (pc == 889 || pc == 1004 || pc == 1017) then guard (segment s pc)
    if !first && pc == 889 then return .again (← s.int 5) (← s.int 4) (← s.dec 2) (← s.power)
    if !first && pc == 1004 then return .complete (← s.int 4) (← s.power)
    if pc = 1017 then return .result (← s.dec 24)
    let w := fetch t pc
    match instruction t pc with
    | .next => fragment t fuel (pc+1) (← ordinary s w) false
    | .jump dest => fragment t fuel dest s false
    | .host 4 =>
      guard (pc == 42 && segment s pc)
      let .publishedTable ← s.reg 10 | none
      let .imm code ← s.reg 11 | none
      guard (s.zeros [12,13,14,15])
      return .abort code
    | .host op =>
      let next ← service s op
      fragment t fuel (pc+1) { next with calls := (pc,op)::s.calls } false
    | .branch dest =>
      guard (x w = 0 ∧ (w >>> 24 = 0x40 ∨ w >>> 24 = 0x41))
      let .flag test rev ← s.reg (d w) | none
      guard (segment s pc)
      let next := { s with calls := [] }
      let taken ← fragment t fuel dest next false
      let other ← fragment t fuel (pc+1) next false
      if (w >>> 24 == 0x41) != rev then return .branch test taken other
      else return .branch test other taken
    | _ => none

def extract (f : File) : Option Code := do
  let arg := (56,Word.integer .id)
  let acc := (112,Word.decimal .power)
  let init := State.mk [(6,.integer .step)] [arg] []
  let loop := State.mk [(5,.integer .count),(4,.integer .remaining),(2,.decimal .factor)] [acc] []
  let exit := State.mk [] [arg,acc] []
  return ⟨← fragment (text f) 100 815 init true, ← fragment (text f) 100 889 loop true,
    ← fragment (text f) 20 1004 exit true⟩

def ratio := D.exactDiv (.add (.lit 1_000_000) (.cast .step)) (.lit 1_000_000)

def start : Program :=
  .branch (.gt .step (.lit 0))
    (.branch (.le .step (.lit 100_000))
      (.branch (.ge .id (.lit (-200_000)))
        (.branch (.le .id (.lit 200_000))
          (.branch (.lt .id (.lit 0))
            (.again (.lit 0) (.sub (.lit 0) .id) ratio (.lit 1))
            (.again (.lit 0) .id ratio (.lit 1)))
          (.abort 7))
        (.abort 7))
      (.abort 6))
    (.abort 6)

def advance (acc : D) : Program :=
  let countNext := I.add .count (.lit 1)
  let square := D.multiply .factor .factor
  .branch (.gt .half (.lit 0))
    (.branch (.atMost square (.lit 20_000))
      (.again countNext .half square acc) (.abort 7))
    (.again countNext .half .factor acc)

def body : Program :=
  let done := Program.complete .remaining .power
  let product := D.multiply .power .factor
  .branch (.lt .count (.lit 18))
    (.branch (.eq .remaining (.lit 0)) done
      (.branch (.eq .parity (.lit 1))
        (.branch (.atMost product (.lit 20_000)) (advance product) (.abort 7))
        (advance .power)))
    done

def finish : Program :=
  .branch (.lt .id (.lit 0)) (.result (.reciprocal .power)) (.result .power)

def expected : Code := ⟨start,body,finish⟩

def check (f : File) :=
  signature f && decide (CodeRouteMirror.errorLiteral f) &&
    numbers.all (fun n => decide (CodeQuoteLiterals.numeric f n.1 n.2)) &&
    decide (extract f = some expected)

theorem checked {f : File} (ok : check f = true) :
    signature f = true ∧ CodeRouteMirror.errorLiteral f ∧
    (∀ n ∈ numbers, CodeQuoteLiterals.numeric f n.1 n.2) ∧ extract f = some expected := by
  simpa only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] using ok

theorem aborts :
    CodeRouteMirror.errors[6 - 1]? = some "InvalidBinStep" ∧
    CodeRouteMirror.errors[7 - 1]? = some "InvalidBinId" := by decide +kernel

end SoraSwap.CodeBinPrice
