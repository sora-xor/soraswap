/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeQuoteIR

/-!
Extract the conditional expressions and call order directly from the
image. Failure to decode either branch invalidates the extraction.
An explicit host abort is a valid program with no successful return.
-/
namespace SoraSwap.CodeQuoteMachine
open CodeQuoteIR
open CodeImage (File text)
open CodeFlow (fetch instruction)
open CodeValues (d x y)

def ordinary (file : File) (f : Shape) (s : State) (w : Nat) : Option State := do
  let a := s.reg (x w)
  let r := d w
  guard (r < 32)
  if w >>> 24 = 0x31 then return ← store f s (s.reg r) (y w) a
  let v ← match w >>> 24 with
    | 0x30 => load f s a (y w)
    | 0x34 => some (.literal (w % 65536))
    | 0x35 => (CodeBinding.scalar file (w % 65536)).map Word.immediate
    | 0x20 => plus a (signed (y w))
    | 0x01 =>
      match s.reg (y w) with
      | .immediate n => plus a n
      | _ => none
    | 0x23 =>
      if y w != 1 then none else
      match a with
      | .immediate 0 => some (.immediate 1)
      | .immediate 1 => some (.immediate 0)
      | .value e => if e.boolean then some (.negated e) else none
      | _ => none
    | _ => none
  return s.set r v

def arithmetic (op : Nat) (a b : Expr) : Option Word :=
  match op with
  | 0x10105 => some (.value (.intAdd a b))
  | 0x10143 => some (.value (.add a b))
  | 0x10106 => some (.difference a b)
  | 0x10107 => some (.value (.mul a b))
  | 0x1010a => some (.value (.intEq a b))
  | 0x1014a => some (.value (.eq a b))
  | 0x1010d => some (.value (.intLe a b))
  | 0x1014d => some (.value (.le a b))
  | 0x10117 => some (.value (.maximum a b))
  | 0x10144 => some (.value (.sub a b))
  | 0x1014e => some (.value (.lt b a))
  | 0x1014f => some (.value (.le b a))
  | _ => none

/-- Integer zero and quantity zero have the same mathematical value.
    Check literal kinds before erasing that distinction. -/
def compatible (op : Nat) : Word → Bool
  | .literal 20 | .literal 75 => op ≥ 0x10143
  | .literal 6 | .literal 55 | .literal 59 => op < 0x10143
  | _ => true

def service (s : State) (op : Nat) : Option Word := do
  let a := s.reg 10
  let b := s.reg 11
  match op with
  | 0xe0 => return a
  | 0x50 =>
    let .literal key := a | none
    return .raw key
  | 0x10036 =>
    let .literal tag := a | none
    let .raw key := b | none
    guard (schema key == some tag)
    return .unpack key
  | 0x10001 =>
    guard (decide (a = .immediate 3))
    return .asset (← b.expr)
  | 0x10115 =>
    let .difference left right := a | none
    return .value (.dist left right)
  | 0x10120 => return .decimalInt (← a.expr)
  | 0x10142 => return .decimalQty (← a.expr)
  | 0x10124 =>
    let .decimalQty q := a | none
    guard (decide (b = .literal 83))
    return .weight q
  | 0x1012d =>
    let .weight q := a | none
    return .value q
  | 0x10147 =>
    guard (decide (b = .literal 53 ∧ s.reg 13 = .immediate 2 ∧ s.reg 14 = .immediate 0))
    return .value (.floor (← a.expr) (← (s.reg 12).expr))
  | 0x10150 =>
    guard (decide (s.reg 14 = .immediate 2 ∧ s.reg 15 = .immediate 0))
    let q ← a.expr
    let scale ← (s.reg 13).expr
    match b,s.reg 12 with
    | .decimalInt rate,.literal 51 => return .value (.rounded q rate (.num 10000) scale)
    | .decimalQty amount,.decimalQty total => return .value (.rounded q amount total scale)
    | _,_ => none
  | _ =>
    guard (compatible op a && compatible op b)
    arithmetic op (← a.expr) (← b.expr)

inductive Step where
  | next (dest : Nat) (s : State)
  | fork (condition : Expr) (yes no : Nat) (s : State)
  | invoke (dest size : Nat) (args : List Expr) (s : State)
  | stop (p : Program)

def branch (w i dst : Nat) (s : State) : Option Step := do
  guard (x w == 0 && (w >>> 24 == 0x40 || w >>> 24 == 0x41))
  let yes := if w >>> 24 = 0x41 then dst else i+1
  let no := if w >>> 24 = 0x41 then i+1 else dst
  match s.reg (d w) with
  | .immediate n => return .next (if n = 0 then no else yes) s
  | .value e =>
    guard e.boolean
    return .fork e yes no s
  | .negated e => return .fork e no yes s
  | _ => none

def call (f : Shape) (s : State) (i dest : Nat) : Option Step := do
  let child ← shape dest
  let .immediate n := s.reg 11 | none
  let .frame base := s.reg 12 | none
  let .immediate count := s.reg 13 | none
  guard (decide (s.reg 31 = .frame (top - f.bytes)))
  guard (within f base count && n == child.args && count == child.results)
  return .invoke dest count (← arguments f s n) (s.spill i base count)

def step (file : File) (f : Shape) (i : Nat) (s : State) : Option Step := do
  let t := text file
  guard (i < t.size)
  let w := fetch t i
  match instruction t i with
  | .bad | .halt => none
  | .jump dst => return .next dst s
  | .next => return .next (i+1) (← ordinary file f s w)
  | .branch dst => branch w i dst s
  | .call dst => call f s i dst
  | .ret => return .stop (.done (← returned f s))
  | .host 4 => return .stop .abort
  | .host op => return .next (i+1) (s.host (← service s op))

def merge (e : Expr) : Program → Program → Program
  | .abort,.abort => .abort
  | p,q => .branch e p q

def trace (file : File) (f : Shape) : Nat → Nat → State → Option Program
  | 0,_,_ => none
  | fuel+1,i,s => do
    match ← step file f i s with
    | .next j t => trace file f fuel j t
    | .fork e j k t => return merge e (← trace file f fuel j t) (← trace file f fuel k t)
    | .invoke dest size args t => return .invoke i dest size args (← trace file f fuel (i+1) t)
    | .stop p => return p

def allocated (file : File) (f : Shape) :=
  let w := fetch (text file) f.root
  if f.bytes ≤ 128 then w == 0x201f1f00 + (256 - f.bytes)
  else w >>> 16 == 0x351a && CodeBinding.scalar file (w % 65536) == some (2^64 - f.bytes) &&
       fetch (text file) (f.root+1) == 0x011f1f1a

def extract (file : File) (pc : Nat) : Option Program := do
  let f ← shape pc
  guard (allocated file f)
  trace file f 600 pc initial

end SoraSwap.CodeQuoteMachine
