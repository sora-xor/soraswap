/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeQuoteMachine

/-!
Recover DLMM router branches, calls, transfers and returns. The router
has its own literal table. Never interpret indices as N3x constants.
-/
namespace SoraSwap.CodeRouteMachine
open CodeImage (File text)
open CodeFlow (fetch instruction)
open CodeQuoteIR (Expr Shape State Word get top within initial saved)
open CodeQuoteMachine (ordinary allocated branch)

inductive Program where
  | abort
  | done (value : Expr)
  | branch (condition : Expr) (yes no : Program)
  | invoke (pc dst : Nat) (args : List Expr) (next : Program)
  | pool (pc descriptor : Nat) (receiver : Expr) (args : List Expr) (next : Program)
  | transfer (pc : Nat) (src dst asset q : Expr) (next : Program)
  deriving DecidableEq, Repr

def functions : List Shape := [
  ⟨116,48,1,1⟩,⟨1209,112,3,1⟩,⟨1444,64,2,1⟩,⟨1467,64,2,1⟩,
  ⟨1490,64,3,1⟩,⟨1513,144,3,1⟩,⟨2101,80,2,1⟩]

def shape (pc : Nat) :=
  (⟨1269,96,5,1⟩ :: functions).find? fun a => a.root == pc

def schema : Nat → Option Nat
  | 12 => some 5
  | 14 | 15 => some 13
  | 16 => some 1
  | 18 => some 17
  | _ => none

def value : Word → Option Expr
  | .value e => some e
  | _ => none

def argument : Word → Option Expr
  | .literal 6 => some (.num 0)
  | .literal 9 => some (.num 1)
  | w => value w

def service (s : State) (op : Nat) : Option State := do
  let a := s.reg 10
  let b := s.reg 11
  match op with
  | 0xe0 => return s
  | 0xa4 => return s.host (.value (.field 0))
  | 0x50 =>
    let .literal k := a | none
    guard (schema k).isSome
    return s.host (.raw k)
  | 0x10036 =>
    let .literal tag := a | none
    let .raw k := b | none
    guard (schema k == some tag)
    return s.host (.unpack k)
  | 0x10001 =>
    guard (decide (a = .immediate 3))
    return s.host (.asset (← value b))
  | 0x1010a =>
    return s.host (.value (.intEq (← value a) (← argument b)))
  | 0x1014e =>
    guard (decide (b = .literal 29))
    return s.host (.value (.lt (.num 0) (← value a)))
  | 0x1014a =>
    return s.host (.value (.eq (← value a) (← value b)))
  | 0x10147 =>
    guard (decide (b = .literal 36 ∧ s.reg 13 = .immediate 2 ∧ s.reg 14 = .immediate 0))
    return s.host (.value (.floor (← value a) (← value (s.reg 12))))
  | _ => none

def invoke (f : Shape) (s : State) (pc dest : Nat) : Option (List Expr × State) := do
  let child ← shape dest
  let .frame start := s.reg 10 | none
  let .immediate n := s.reg 11 | none
  let .frame base := s.reg 12 | none
  let .immediate count := s.reg 13 | none
  guard (decide (s.reg 31 = .frame (top - f.bytes)))
  guard (within f start n && within f base count && n == child.args && count == child.results)
  let args ← (List.range n).mapM fun i => argument (get s.stack (start+8*i))
  return (args,s.spill pc base count)

/-- The only accepted fresh heap blocks contain two or four contiguous
    argument words. Check every store, descriptor load, receiver move,
    output address and arity through the CALL_CONTRACT instruction. -/
def block (direct : Bool) (descriptor : Nat) : List Nat :=
  if direct then
    [0x20040a00,0x31041800,0x31041708,0x31040910,0x31040618,0x200a0800,
     0x340b0000 + descriptor,0x200c0400,0x350d002f,0x200e1f68,0x350f0003,0x600000a9]
  else
    [0x20040a00,0x31041800,0x31040908,0x200a0700,0x340b0000 + descriptor,
     0x200c0400,0x350d002d,0x351a0031,0x010e1f1a,0x350f0003,0x600000a9]

structure External where
  pc : Nat
  descriptor : Nat
  receiver : Expr
  args : List Expr
  state : State

def external (file : File) (f : Shape) (i : Nat) (s : State) : Option External := do
  let .immediate size := s.reg 10 | none
  guard (size == 16 || size == 32)
  let direct := size == 32
  let t := text file
  let descriptor := fetch t (i + if direct then 7 else 5) % 65536
  let words := block direct descriptor
  let pc := i + words.length
  guard (pc < t.size && words == (List.range words.length).map (fun j => fetch t (i+1+j)))
  guard (CodeBinding.scalar file 3 == some 1)
  let .frame sp := s.reg 31 | none
  let base := sp + if direct then 104 else 128
  guard (sp == top - f.bytes && within f base 1)
  let receiver ← value (s.reg (if direct then 8 else 7))
  let a ← value (s.reg 24)
  let b ← value (s.reg 9)
  let args ← if direct then do
      guard (CodeBinding.scalar file 47 == some 4 && decide (s.reg 6 = .immediate 1))
      pure [a,← value (s.reg 23),b,Expr.num 1]
    else do
      guard (CodeBinding.scalar file 45 == some 2 && CodeBinding.scalar file 49 == some 128)
      pure [a,b]
  return ⟨pc,descriptor,receiver,args,(s.spill pc base 1).set 4 .unknown⟩

def finish (f : Shape) (s : State) : Option Program := do
  guard (decide (s.reg 31 = .frame top ∧ s.reg 10 = .output ∧ s.reg 11 = .immediate 1))
  guard (saved.all fun r => decide (s.reg r = .saved r))
  match get s.out 0 with
  | .immediate 0 => guard (f.root == 2101); return .done (.num 0)
  | .literal 8 => guard (f.root == 116); return .done (.num 28)
  | .value e => return .done e
  | _ => none

def trace (file : File) (f : Shape) : Nat → Nat → State → Option Program
  | 0,_,_ => none
  | fuel+1,i,s => do
    let t := text file
    guard (i < t.size)
    match instruction t i with
    | .bad | .halt => none
    | .jump j => trace file f fuel j s
    | .next => trace file f fuel (i+1) (← ordinary file f s (fetch t i))
    | .branch dst =>
      match ← branch (fetch t i) i dst s with
      | .next j u => trace file f fuel j u
      | .fork e j k u =>
        return .branch e (← trace file f fuel j u) (← trace file f fuel k u)
      | _ => none
    | .call dst =>
      let (args,u) ← invoke f s i dst
      return .invoke i dst args (← trace file f fuel (i+1) u)
    | .ret => finish f s
    | .host 4 => return .abort
    | .host 0xf0 =>
      let c ← external file f i s
      return .pool c.pc c.descriptor c.receiver c.args (← trace file f fuel (c.pc+1) c.state)
    | .host 0x2c =>
      guard (decide (s.reg 14 = .immediate 0))
      return .transfer i (← value (s.reg 10)) (← value (s.reg 11)) (← value (s.reg 12))
        (← value (s.reg 13)) (← trace file f fuel (i+1) (s.host .unknown))
    | .host op => trace file f fuel (i+1) (← service s op)

def extract (file : File) (pc : Nat) : Option Program := do
  let f ← functions.find? fun a => a.root == pc
  guard (allocated file f)
  trace file f 400 pc initial

end SoraSwap.CodeRouteMachine
