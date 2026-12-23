/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeQuoteMachine

/-!
Symbolic execution of the hub's stateful operations. The extracted
sequence records each private call, conditional transfer, supply change,
state write and return. Reject unrecognized branches, reads after writes
to the same key and partial or mismatched one-word store encodings.
-/
namespace SoraSwap.CodeBasketMachine
open CodeImage (File text)
open CodeFlow (instruction fetch)
open CodeQuoteIR
open CodeQuoteMachine (allocated branch ordinary service)
open CodeValues (d x y)

inductive Event where
  | abort
  | require (e : Expr)
  | forbid (e : Expr)
  | call (pc dst n : Nat) (args : List Expr)
  | move (pc : Nat) (src dst asset q : Expr)
  | send (pc : Nat) (src dst asset q : Expr)
  | mint (pc : Nat) (toAccount asset q : Expr)
  | burn (pc : Nat) (fromAccount asset q : Expr)
  | save (pc key : Nat) (value : Expr)
  | done (value : Expr)
  deriving DecidableEq, Repr

abbrev Path := List Event
abbrev Schema := Nat → Option Nat

def functions : List Shape := [
  ⟨63,48,1,1⟩,⟨100,48,0,1⟩,⟨183,192,1,1⟩,⟨580,112,1,1⟩,
  ⟨805,224,3,1⟩,⟨3074,80,1,1⟩]

def shape (pc : Nat) := functions.find? fun a => a.root == pc

/-- Zero is reserved for the authority. No state key uses this index. -/
def actor := Expr.field 0

def join (e : Expr) : Path → Path → Option Path
  | [.abort],[.abort] => some [.abort]
  | [.abort],no => some (.forbid e :: no)
  | yes,[.abort] => some (.require e :: yes)
  | .move pc a b k q :: yes,no =>
    if e = .lt (.num 0) q ∧ yes = no then some (.send pc a b k q :: no) else none
  | _,_ => none

def pack (file : File) (types : Schema) (f : Shape) (i : Nat) (s : State) :
    Option (Nat × Expr) := do
  let .literal tag := s.reg 10 | none
  let .frame base := s.reg 11 | none
  let .immediate 1 := s.reg 12 | none
  guard (within f base 1)
  let word := get s.stack base
  let value ← word.expr
  let t := text file
  guard (i+3 < t.size)
  guard (fetch t (i+1) == 0x200b0a00)
  let key := fetch t (i+2)
  guard (key >>> 16 == 0x340a && fetch t (i+3) == 0x60000051)
  let index := key % 65536
  guard (types index == some tag && (tag == 3 || tag == 5))
  match word with
  | .literal 20 => guard (tag == 3)
  | .value _ => pure ()
  | _ => none
  return (index,value)

def invoke (f : Shape) (s : State) (i dest : Nat) : Option (Event × State) := do
  let child ← if dest = 63 ∨ dest = 100 then shape dest else CodeQuoteIR.shape dest
  let .immediate n := s.reg 11 | none
  let .frame base := s.reg 12 | none
  let .immediate count := s.reg 13 | none
  guard (decide (s.reg 31 = .frame (top - f.bytes)))
  guard (within f base count && n == child.args && count == child.results)
  return (.call i dest count (← arguments f s n),s.spill i base count)

def effect (s : State) (i op : Nat) : Option Event := do
  let a ← (s.reg 10).expr
  let b ← (s.reg 11).expr
  let c ← (s.reg 12).expr
  match op with
  | 0x22 => return .mint i a b c
  | 0x23 => return .burn i a b c
  | 0x2c =>
    guard (decide (s.reg 14 = .immediate 0))
    return .move i a b c (← (s.reg 13).expr)
  | _ => none

def readHost (types : Schema) (written : List Nat) (s : State) (op : Nat) : Option State := do
  match op with
  | 0xe0 => return s
  | 0xa4 => return s.host (.value actor)
  | 0x5f =>
    return s.host (.value (.eq (← (s.reg 10).expr) (← (s.reg 11).expr)))
  | 0x50 =>
    let .literal k := s.reg 10 | none
    guard (!written.contains k && (types k).isSome)
    return s.host (.raw k)
  | 0x10036 =>
    let .literal tag := s.reg 10 | none
    let .raw k := s.reg 11 | none
    guard (types k == some tag)
    return s.host (.unpack k)
  | 0x1010f =>
    guard (decide (s.reg 11 = .literal 55))
    return s.host (.value (.intLe (.num 0) (← (s.reg 10).expr)))
  | 0x1014e =>
    guard (decide (s.reg 11 = .literal 20))
    return s.host (← service s op)
  | 0x1010d | 0x10143 | 0x10144 => return s.host (← service s op)
  | _ => none

def next (file : File) (f : Shape) (s : State) (w : Nat) : Option State :=
  if w >>> 24 = 0x23 ∧ y w = 1 ∧ d w < 32 then
    match s.reg (x w) with
    | .negated e => some (s.set (d w) (.value e))
    | _ => ordinary file f s w
  else ordinary file f s w

def finish (f : Shape) (s : State) : Option Path := do
  let unit := [63,100,3074].contains f.root
  let [v] ← returned (if unit then { f with root := 26 } else f) s | none
  if unit then guard (decide (get s.out 0 = .immediate 0))
  return [.done v]

def trace (file : File) (types : Schema) (f : Shape) :
    Nat → Nat → State → List Nat → Option Path
  | 0,_,_,_ => none
  | fuel+1,i,s,written => do
    let t := text file
    guard (i < t.size)
    match instruction t i with
    | .bad | .halt => none
    | .jump j => trace file types f fuel j s written
    | .next => trace file types f fuel (i+1) (← next file f s (fetch t i)) written
    | .branch dst =>
      match ← branch (fetch t i) i dst s with
      | .next j u => trace file types f fuel j u written
      | .fork e j k u =>
        join e (← trace file types f fuel j u written) (← trace file types f fuel k u written)
      | _ => none
    | .call dst =>
      let (event,u) ← invoke f s i dst
      return event :: (← trace file types f fuel (i+1) u written)
    | .ret => finish f s
    | .host 4 => return [.abort]
    | .host 0x10035 =>
      let (k,value) ← pack file types f i s
      guard (!written.contains k)
      return .save (i+3) k value :: (← trace file types f fuel (i+4) (s.host .unknown) (k::written))
    | .host op =>
      if [0x22,0x23,0x2c].contains op then
        return (← effect s i op) :: (← trace file types f fuel (i+1) (s.host .unknown) written)
      else trace file types f fuel (i+1) (← readHost types written s op) written

def extract (file : File) (types : Schema) (pc : Nat) : Option Path := do
  let f ← shape pc
  guard (allocated file f)
  trace file types f 500 pc initial []

end SoraSwap.CodeBasketMachine
