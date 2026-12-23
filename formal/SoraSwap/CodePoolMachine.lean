/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFillBlocks
import SoraSwap.CodeRouteRecord

/-!
Symbolically execute the DLMM pool's quote and swap entrypoints, the
common transfer helper and the final debit block. The nested plan call
returns three independent words. Keep the fill-processing phase explicit
in the direction program. Its postcondition is a separate obligation.
-/
namespace SoraSwap.CodePoolMachine
open CodeImage (File text)
open CodeFlow (fetch)
open CodeC10Control (instruction)
open CodeQuoteIR (Expr Shape State Word get top within initial saved)
open CodeC10Router (ordinary branch)
open CodePoolABI (allocated)
open CodePoolABI (view plan direction aborts)

def swap : Shape := ⟨6971,160,3,1⟩
def base : Shape := ⟨7060,112,2,1⟩
def quote : Shape := ⟨7097,112,2,1⟩
def move : Shape := ⟨4257,80,4,1⟩
def account : Shape := ⟨2981,16,0,1⟩

inductive Program where
  | abort (code : Nat)
  | done (values : List Expr)
  | branch (condition : Expr) (yes no : Program)
  | invoke (pc target : Nat) (args : List Expr) (next : Program)
  | fills (handle : Expr) (next : Program)
  | send (pc : Nat) (src dst asset amount : Expr) (next : Program)
  deriving DecidableEq, Repr

def value : Word → Option Expr
  | .value e => some e
  | _ => none

def number : Word → Option Expr
  | .literal 0 => some (.num 0)
  | .literal 9 => some (.num 1)
  | w => value w

def schema : Nat → Option Nat
  | 15 => some 16
  | 58 | 60 => some 59
  | _ => none

def service (s : State) (op : Nat) : Option State := do
  let a := s.reg 10
  let b := s.reg 11
  match op with
  | 0xa4 => return s.host (.value (.field 0))
  | 0x10027 => return s.host (.value (.field 1))
  | 0xe0 => return s
  | 0x50 =>
    let .literal k := a | none
    guard (schema k).isSome
    return s.host (.raw k)
  | 0x10036 =>
    let .literal tag := a | none
    let .raw k := b | none
    guard (schema k == some tag)
    return s.host (.unpack k)
  | 0x1010a =>
    return s.host (.value (.intEq (← number a) (← number b)))
  | 0x5f | 0x1014a =>
    return s.host (.value (.eq (← value a) (← value b)))
  | 0x10144 =>
    guard ([12,13,14].all (fun r => decide (s.reg r = .immediate 0)))
    return s.host (.value (.sub (← value a) (← value b)))
  | 0x1014e =>
    guard (decide (b = .literal 37))
    return s.host (.value (.lt (.num 0) (← value a)))
  | 0x1014f =>
    return s.host (.value (.le (← value b) (← value a)))
  | _ => none

def invoke (f : Shape) (s : State) (pc target : Nat) : Option (List Expr × State) := do
  let child ← [plan,direction,move].find? fun a => a.root == target
  let .frame args := s.reg 10 | none
  let .frame result := s.reg 12 | none
  guard (decide (s.reg 31 = .frame (top - f.bytes) ∧
    s.reg 11 = .immediate child.args ∧ s.reg 13 = .immediate child.results))
  guard (within f args child.args && within f result child.results)
  let xs ← (List.range child.args).mapM fun i => number (get s.stack (args+8*i))
  return (xs,s.spill pc result child.results)

def finish (f : Shape) (s : State) : Option Program := do
  guard (decide (s.reg 31 = .frame top ∧ s.reg 10 = .output ∧ s.reg 11 = .immediate f.results))
  guard (saved.all fun r => decide (s.reg r = .saved r))
  let xs ← (List.range f.results).mapM fun i => do
    let w := get s.out i
    if f.root = move.root then
      guard (decide (w = .immediate 0))
      return Expr.num 0
    value w
  return .done xs

def instructionWord (file : File) (f : Shape) (s : State) (w : Nat) : Option State := do
  if let some (.immediate 0x23 d x 1) := CodeC10Word.decode w then
    if let .negated e := s.reg x then return s.set d (Word.value e)
  ordinary file f s w

def fork (f : Shape) (s : State) (w pc dst : Nat) : Option CodeQuoteMachine.Step := do
  let some (.branch op x y _) := CodeC10Word.decode w | none
  if f.root = view.root ∧ s.reg x = .value (.arg 3) then
    guard (op = 0x40 ∧ y = 0)
    return CodeQuoteMachine.Step.fork (.intEq (.arg 3) (.num 1)) (pc+1) dst s
  branch w pc dst s

/-- Keep the original arguments, saved registers and two plan quantities
    across the fill loop. Its scratch words are unavailable afterward. -/
def resume (s : State) : Option State := do
  let frame := top - direction.bytes
  guard (decide (s.reg 31 = .frame frame))
  let slots := [0,16,24,32,40,48,56,72,80,88,96,104,112,120,128,136,144]
  return ⟨[(31,.frame frame)],slots.map (fun n => (frame+n,get s.stack (frame+n))),[]⟩

def trace (file : File) (f : Shape) : Nat → Nat → State → Option Program
  | 0,_,_ => none
  | fuel+1,pc,s => do
    let t := text file
    guard (pc < t.size)
    if pc = 6796 then
      guard (decide (f = direction) && CodeFillBlocks.gate file s)
      return .fills (← value (s.reg 6)) (← trace file f fuel 6881 (← resume s))
    match instruction t pc with
    | .bad | .halt => none
    | .jump dst => trace file f fuel dst s
    | .next => trace file f fuel (pc+1) (← instructionWord file f s (fetch t pc))
    | .branch dst =>
      match ← fork f s (fetch t pc) pc dst with
      | .next i r => trace file f fuel i r
      | .fork e yes no r => return .branch e (← trace file f fuel yes r) (← trace file f fuel no r)
      | _ => none
    | .call dst =>
      let (args,post) ← invoke f s pc dst
      return .invoke pc dst args (← trace file f fuel (pc+1) post)
    | .ret => finish f s
    | .host 0xe0 =>
      if pc = 96 then
        let .immediate code := s.reg 11 | none
        guard (decide (s.reg 10 = .literal 4) && aborts t)
        return .abort code
      trace file f fuel (pc+1) s
    | .host 0x2c =>
      guard (decide (f = move ∧ s.reg 14 = .immediate 0))
      return .send pc (← value (s.reg 10)) (← value (s.reg 11)) (← value (s.reg 12))
        (← value (s.reg 13)) (← trace file f fuel (pc+1) (s.host .unknown))
    | .host op => trace file f fuel (pc+1) (← service s op)

def extract (file : File) (f : Shape) : Option Program := do
  guard (allocated file f)
  trace file f 200 f.root initial

end SoraSwap.CodePoolMachine
