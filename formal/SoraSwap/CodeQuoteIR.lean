/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeData

/-!
Symbolic instructions for the N3x read-only calculations. A word used
by an arithmetic host must have a value expression. Frame addresses,
table indices, saved words and handles are separate. Calls pass a
snapshot of the argument table and bind their results to a call PC.
-/
namespace SoraSwap.CodeQuoteIR

inductive Expr where
  | num (n : Nat)
  | arg (index : Nat)
  | field (key : Nat)
  | result (pc index : Nat)
  | intAdd (x y : Expr)
  | intEq (x y : Expr)
  | intLe (x y : Expr)
  | add (x y : Expr)
  | sub (x y : Expr)
  | mul (x y : Expr)
  | dist (x y : Expr)
  | maximum (x y : Expr)
  | eq (x y : Expr)
  | le (x y : Expr)
  | lt (x y : Expr)
  | floor (x scale : Expr)
  | rounded (x mul divisor scale : Expr)
  | readable (asset : Expr)
  | hasScale (asset : Expr)
  | scale (asset : Expr)
  deriving DecidableEq, Repr

def Expr.boolean : Expr → Bool
  | .eq .. | .lt .. | .le .. | .intEq .. | .intLe .. | .readable .. | .hasScale .. => true
  | _ => false

inductive Program where
  | abort
  | done (values : List Expr)
  | branch (e : Expr) (yes no : Program)
  | invoke (pc target size : Nat) (args : List Expr) (next : Program)
  deriving DecidableEq, Repr

inductive Word where
  | unknown
  | saved (index : Nat)
  | table
  | output
  | frame (offset : Nat)
  | immediate (n : Nat)
  | literal (index : Nat)
  | raw (key : Nat)
  | unpack (key : Nat)
  | asset (name : Expr)
  | optional (name : Expr)
  | decimalInt (value : Expr)
  | decimalQty (value : Expr)
  | weight (value : Expr)
  | difference (x y : Expr)
  | negated (x : Expr)
  | value (x : Expr)
  deriving DecidableEq, Repr

def Word.expr : Word → Option Expr
  | .value e => some e
  | .literal 6 => some (.num 1)
  | .literal 13 => some (.num 28)
  | .literal 20 | .literal 55 => some (.num 0)
  | .literal 59 => some (.num 10000)
  | .literal 75 => some (.num (10^46 * 10^28))
  | _ => none

/-- State key and KSV1 schema literal indices. -/
def schema (key : Nat) : Option Nat :=
  if [2,27,28,29].contains key then some 3
  else if [4,50,62,63,64,65,66].contains key then some 5
  else if [22,24,25,26].contains key then some 23
  else none

structure Shape where
  root : Nat
  bytes : Nat
  args : Nat
  results : Nat
  deriving DecidableEq, Repr

def functions : List Shape := [
  ⟨26,48,0,1⟩,⟨136,48,1,1⟩,⟨1241,96,2,1⟩,⟨1304,48,3,1⟩,⟨1401,48,2,1⟩,
  ⟨1909,112,3,1⟩,⟨2038,208,3,4⟩,⟨2664,80,3,1⟩,⟨2690,96,1,1⟩,⟨2724,80,1,3⟩,
  ⟨2750,112,5,2⟩,⟨2821,160,1,6⟩,⟨3132,48,3,1⟩,⟨3232,32,1,1⟩]

def shape (pc : Nat) := functions.find? fun a => a.root == pc

def top := 1024

def within (f : Shape) (start count : Nat) :=
  start % 8 == 0 && top - f.bytes ≤ start && start + 8*count ≤ top

abbrev Cells := List (Nat × Word)
def get (m : Cells) (k : Nat) := (m.lookup k).getD .unknown

structure State where
  regs : Cells
  stack : Cells
  out : Cells

def saved := [1,2,3,4,5,6,7,8,9,23,24]

def initial : State :=
  ⟨[(10,.table),(12,.output),(31,.frame top)] ++ saved.map (fun i => (i,.saved i)),[],[]⟩

def State.reg (s : State) (r : Nat) := if r = 0 then Word.immediate 0 else get s.regs r

def State.set (s : State) (r : Nat) (w : Word) := { s with regs := (r,w)::s.regs }

def State.host (s : State) (w : Word) :=
  { s with regs := (10,w)::(11,.unknown)::(12,.unknown)::(13,.unknown)::
      (14,.unknown)::(15,.unknown)::s.regs }

/-- A private return preserves only the callee-saved registers and the
    frame outside the output area. r1 is the continuation. -/
def State.spill (s : State) (pc start count : Nat) :=
  { s with
    regs := (1,.unknown) :: (31,s.reg 31) ::
      saved.tail.map (fun r => (r,s.reg r))
    stack := (List.range count).map (fun i => (start+8*i,Word.value (.result pc i))) ++ s.stack }

def plus : Word → Nat → Option Word
  | .frame a,n => some (.frame ((a+n) % 2^64))
  | w,0 => some w
  | .immediate a,n => some (.immediate ((a+n) % 2^64))
  | _,_ => none

def signed (x : Nat) := if x < 128 then x else 2^64 + x - 256

def addr (a off : Nat) := (a + signed off) % 2^64

def load (f : Shape) (s : State) (base : Word) (off : Nat) : Option Word :=
  match base with
  | .table => if off % 8 = 0 ∧ off / 8 < f.args then some (.value (.arg (off/8))) else none
  | .frame a => if within f (addr a off) 1 then some (get s.stack (addr a off)) else none
  | .unpack k => if off = 8 then some (.value (.field k)) else none
  | .asset x =>
    if off = 0 then some (.value (.readable x))
    else if off = 48 then some (.optional x)
    else if [8,16,24,32,40,56].contains off then some .unknown else none
  | .optional x =>
    if off = 0 then some (.value (.hasScale x))
    else if off = 8 then some (.value (.scale x)) else none
  | _ => none

def store (f : Shape) (s : State) (base : Word) (off : Nat) (w : Word) : Option State :=
  match base with
  | .output =>
    if off % 8 = 0 ∧ off / 8 < f.results then some {s with out := (off/8,w)::s.out} else none
  | .frame a =>
    if within f (addr a off) 1 then some {s with stack := (addr a off,w)::s.stack} else none
  | _ => none

def arguments (f : Shape) (s : State) (n : Nat) : Option (List Expr) := do
  if n = 0 then return []
  let .frame base := s.reg 10 | none
  guard (within f base n)
  (List.range n).mapM fun i => (get s.stack (base+8*i)).expr

def returned (f : Shape) (s : State) : Option (List Expr) := do
  guard (decide (s.reg 31 = .frame top ∧ s.reg 10 = .output ∧ s.reg 11 = .immediate f.results))
  guard (saved.all fun r => decide (s.reg r = .saved r))
  (List.range f.results).mapM fun i =>
    match get s.out i with
    | .immediate 0 => if f.root = 26 then some (.num 0) else none
    | w => w.expr

end SoraSwap.CodeQuoteIR
