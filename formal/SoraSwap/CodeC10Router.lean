/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Literals
import SoraSwap.CodeRouteMachine

/-!
Extract router calls and principal operations from C10. A returning pool
call overwrites the declared output range with fresh result expressions.
The two router directions share a frame offset but have distinct call PCs.
-/
namespace SoraSwap.CodeC10Router
open CodeC10Image (File text)
open CodeFlow (fetch)
open CodeC10Control (instruction)
open CodeC10Word (decode)
open CodeQuoteIR (Expr Shape State Word get top within initial saved plus)
open CodeRouteMachine (Program External value argument schema)

def functions : List Shape := [
  ⟨116,48,1,1⟩,⟨1155,112,3,1⟩,⟨1390,64,2,1⟩,⟨1413,64,2,1⟩,
  ⟨1436,64,3,1⟩,⟨1459,144,3,1⟩,⟨2027,80,2,1⟩]

def shape (pc : Nat) :=
  (⟨1215,96,5,1⟩ :: functions).find? fun a => a.root == pc

def address (base : Nat) (off : Int) := (((base : Int) + off) % (2^64)).toNat

def load (f : Shape) (s : State) (base : Word) (off : Int) : Option Word := do
  match base with
  | .frame a =>
    let loc := address a off
    guard (within f loc 1)
    return get s.stack loc
  | _ =>
    guard (0 ≤ off)
    CodeQuoteIR.load f s base off.toNat

def store (f : Shape) (s : State) (base : Word) (off : Int) (w : Word) : Option State := do
  match base with
  | .frame a =>
    let loc := address a off
    guard (within f loc 1)
    return {s with stack := (loc,w)::s.stack}
  | .output =>
    guard (0 ≤ off)
    CodeQuoteIR.store f s .output off.toNat w
  | _ => none

def ordinary (file : File) (f : Shape) (s : State) (w : Nat) : Option State := do
  match ← decode w with
  | .store v b n => store f s (s.reg b) n (s.reg v)
  | .immediate 0x30 d b n => return s.set d (← load f s (s.reg b) n)
  | .immediate 0x20 d x n => return s.set d (← plus (s.reg x) (address 0 n))
  | .three 1 d x y =>
    let .immediate n := s.reg y | none
    return s.set d (← plus (s.reg x) n)
  | .literal 0x34 d idx =>
    guard (CodeC10Literals.Within file idx ∧ CodeC10Literals.kind file idx = 0)
    return s.set d (.literal idx)
  | .literal 0x35 d idx => return s.set d (.immediate (← CodeC10Literals.scalar file idx))
  | .immediate 0x23 d x 1 =>
    match s.reg x with
    | .immediate 0 => return s.set d (.immediate 1)
    | .immediate 1 => return s.set d (.immediate 0)
    | .value e => if e.boolean then return s.set d (.negated e) else none
    | _ => none
  | _ => none

def branch (w i dst : Nat) (s : State) : Option CodeQuoteMachine.Step := do
  let .branch op x 0 _ ← decode w | none
  guard (op = 0x40 ∨ op = 0x41)
  let yes := if op = 0x41 then dst else i+1
  let no := if op = 0x41 then i+1 else dst
  match s.reg x with
  | .immediate n => return .next (if n = 0 then no else yes) s
  | .value e =>
    guard e.boolean
    return .fork e yes no s
  | .negated e => return .fork e no yes s
  | _ => none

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
    guard (decide (b = .literal 30 ∧ s.reg 13 = .immediate 2 ∧ s.reg 14 = .immediate 0))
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
    [0x20228000,0x31c10000,0x31b90008,0x31490010,0x31310018,0x20520000,
     0x34580000 + descriptor,0x20610000,0x35680028,0x2077c068,0x35780003,0x600000a9]
  else
    [0x20228000,0x31c10000,0x31490008,0x2051c000,0x34580000 + descriptor,
     0x20610000,0x35680026,0x2077c080,0x35780003,0x600000a9]

def external (file : File) (f : Shape) (i : Nat) (s : State) : Option External := do
  let .immediate size := s.reg 10 | none
  guard (size == 16 || size == 32)
  let direct := size == 32
  let t := text file
  let descriptor := fetch t (i + if direct then 7 else 5) % 65536
  let words := block direct descriptor
  let pc := i + words.length
  guard (pc < t.size && words == (List.range words.length).map (fun j => fetch t (i+1+j)))
  guard (CodeC10Literals.scalar file 3 == some 1)
  let .frame sp := s.reg 31 | none
  let base := sp + if direct then 104 else 128
  guard (sp == top - f.bytes && within f base 1)
  let receiver ← value (s.reg (if direct then 8 else 7))
  let a ← value (s.reg 24)
  let b ← value (s.reg 9)
  let args ← if direct then do
      guard (CodeC10Literals.scalar file 40 == some 4 && decide (s.reg 6 = .immediate 1))
      pure [a,← value (s.reg 23),b,Expr.num 1]
    else do
      guard (CodeC10Literals.scalar file 38 == some 2)
      pure [a,b]
  return ⟨pc,descriptor,receiver,args,(s.spill pc base 1).set 4 .unknown⟩

def finish (f : Shape) (s : State) : Option Program := do
  guard (decide (s.reg 31 = .frame top ∧ s.reg 10 = .output ∧ s.reg 11 = .immediate 1))
  guard (saved.all fun r => decide (s.reg r = .saved r))
  match get s.out 0 with
  | .immediate 0 => guard (f.root == 2027); return .done (.num 0)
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
  guard (decide (decode (fetch (text file) pc) = some (.immediate 0x20 31 31 (-(f.bytes : Int)))))
  trace file f 400 pc initial

end SoraSwap.CodeC10Router
