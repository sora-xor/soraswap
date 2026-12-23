/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRouteTable

/-!
Decode the two router administration bodies, the private owner check
and the public two-quote selector. A comparison token is introduced only
after validating its operands. The boolean flags live outside the set of
loadable fields. The owner really is state literal 0 in these bodies.
-/
namespace SoraSwap.CodeRouteControl
open CodeImage (File text)
open CodeFlow (fetch instruction)
open CodeQuoteIR (Word Expr Shape State initial saved get within top)
open CodeQuoteMachine (allocated ordinary)
open CodeValues (d x y)

inductive Test where
  | owner | guardian | zero | one | present | permission | enabled | best
  deriving DecidableEq, Repr

inductive Program where
  | abort (error : Nat)
  | unit
  | returned (index : Nat)
  | branch (test : Test) (yes no : Program)
  | ownerCall (site : Nat) (next : Program)
  | grantee (site : Nat) (next : Program)
  | permission (site : Nat) (grant : Bool) (next : Program)
  | pause (site : Nat) (next : Program)
  deriving DecidableEq, Repr

def owner : Shape := ⟨1,48,0,1⟩
def best : Shape := ⟨1860,32,2,1⟩
def nested : Shape := ⟨1886,96,2,1⟩
def toggle : Shape := ⟨1984,80,1,1⟩

def tests := [Test.owner,.guardian,.zero,.one,.present,.permission,.enabled,.best]

def flag (t : Test) := Expr.eq (.field 90) (.num (tests.idxOf t))

def decode (e : Expr) := tests.find? fun t => decide (flag t = e)

def condition (f : Shape) (s : State) (w : Nat) : State :=
  if f = nested ∧ s.reg (d w) = .value (.arg 1) then
    s.set (d w) (.value (flag .enabled))
  else s

def next (file : File) (f : Shape) (s : State) (w : Nat) : Option State := do
  if w >>> 24 = 0x30 ∧ s.reg (x w) = .optional (.arg 0) then
    guard (d w < 32)
    match y w with
    | 0 => return s.set (d w) (.value (flag .present))
    | 8 => return s.set (d w) (.raw 55)
    | _ => none
  else ordinary file f s w

def compare (a b : Word) : Option Word :=
  match a,b with
  | .value (.field 91),.value (.field 0) => some (.value (flag .owner))
  | .value (.field 91),.value (.field 11) => some (.value (flag .guardian))
  | .literal 56,.raw 55 => some (.value (flag .permission))
  | .literal 56,.literal 58 => some (.immediate 0)
  | _,_ => none

def host (s : State) (op : Nat) : Option State := do
  let a := s.reg 10
  let b := s.reg 11
  match op with
  | 0xe0 => return s
  | 0x50 =>
    let .literal k := a | none
    guard ([0,11,18].contains k)
    return s.host (.raw k)
  | 0x10036 =>
    let .raw k := b | none
    guard ([0,11,18].contains k && decide (a = .literal (if k = 18 then 17 else 1)))
    return s.host (.unpack k)
  | 0xa4 => return s.host (.value (.field 91))
  | 0x5f => return s.host (← compare a b)
  | 0x1010a =>
    guard (decide (a = .value (.arg 0)))
    match b with
    | .literal 6 => return s.host (.value (flag .zero))
    | .literal 9 => return s.host (.value (flag .one))
    | _ => none
  | 0x1014f =>
    guard (decide (a = .value (.arg 0) ∧ b = .value (.arg 1)))
    return s.host (.value (flag .best))
  | 0x7a =>
    guard (decide (a = .value (.arg 0) ∧ b = .literal 55))
    return s.host (.optional (.arg 0))
  | _ => none

def invoke (f : Shape) (s : State) (pc : Nat) (pool : Bool) : Option State := do
  let .frame base := s.reg (if pool then 14 else 12) | none
  guard (within f base 1 && decide (s.reg 31 = .frame (top-f.bytes)))
  if pool then
    guard (decide (s.reg 10 = .value (.field 18) ∧ s.reg 11 = .literal 57 ∧
      s.reg 12 = .immediate 0 ∧ s.reg 13 = .immediate 0 ∧ s.reg 15 = .immediate 1))
  else
    guard (decide (s.reg 10 = .immediate 0 ∧ s.reg 11 = .immediate 0 ∧ s.reg 13 = .immediate 1))
  return s.spill pc base 1

def save (file : File) (f : Shape) (i : Nat) (s : State) : Bool :=
  match s.reg 11 with
  | .frame base =>
    let t := text file
    within f base 1 && i+3 < t.size &&
    decide (s.reg 10 = .literal 5 ∧ s.reg 12 = .immediate 1 ∧
      get s.stack base = .value (.arg 0)) &&
    fetch t (i+1) == 0x200b0a00 && fetch t (i+2) == 0x340a000c && fetch t (i+3) == 0x60000051
  | _ => false

def finish (f : Shape) (s : State) : Option Program := do
  guard (decide (s.reg 31 = .frame top ∧ s.reg 10 = .output ∧ s.reg 11 = .immediate 1))
  guard (saved.all fun r => decide (s.reg r = .saved r))
  if f = best then
    let .value (.arg i) := get s.out 0 | none
    return .returned i
  guard (decide (get s.out 0 = .immediate 0))
  return .unit

def trace (file : File) (f : Shape) : Nat → Nat → State → Option Program
  | 0,_,_ => none
  | fuel+1,i,s => do
    let t := text file
    guard (i < t.size)
    let w := fetch t i
    match instruction t i with
    | .bad | .halt => none
    | .jump j => trace file f fuel j s
    | .next => trace file f fuel (i+1) (← next file f s w)
    | .branch dst =>
      match ← CodeQuoteMachine.branch w i dst (condition f s w) with
      | .next j _ => trace file f fuel j s
      | .fork e j k _ =>
        return .branch (← decode e) (← trace file f fuel j s) (← trace file f fuel k s)
      | _ => none
    | .ret => finish f s
    | .call dest =>
      guard (dest == owner.root)
      return .ownerCall i (← trace file f fuel (i+1) (← invoke f s i false))
    | .host 4 =>
      let .immediate code := s.reg 11 | none
      guard (decide (s.reg 10 = .literal 2) &&
        [12,13,14,15].all fun k => decide (s.reg k = .immediate 0))
      return .abort code
    | .host 0x10035 =>
      guard (save file f i s)
      return .pause (i+3) (← trace file f fuel (i+4) (s.host .unknown))
    | .host 0xa9 =>
      return .grantee i (← trace file f fuel (i+1) (← invoke f s i true))
    | .host op =>
      if op = 0x34 ∨ op = 0x35 then
        guard (decide (s.reg 10 = .value (.result 1944 0) ∧ s.reg 11 = .value (.arg 0)))
        return .permission i (op == 0x34) (← trace file f fuel (i+1) (s.host .unknown))
      else trace file f fuel (i+1) (← host s op)

def extract (file : File) (f : Shape) : Option Program := do
  guard (allocated file f)
  trace file f 190 f.root initial

end SoraSwap.CodeRouteControl
