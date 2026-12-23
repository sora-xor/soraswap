/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePoolTable
import SoraSwap.CodeQuoteEval

/-!
Evaluate a recovered pool program with decoded arguments, a stable
authority and typed state reads. Represent lists by handles. The fill
action specifies where the pool must apply a list, before either
transfer. An abort or missing private result discards the proposal.
-/
namespace SoraSwap.CodePoolEval
open CodeImage (File)
open CodeQuoteEval (Inputs Table eval put)
open CodeQuoteIR (Expr)
open CodePoolMachine (Program extract)
open CodePoolTable (Method)

inductive Action where
  | fills (handle : Nat)
  | transfer (pc src dst asset amount : Nat)
  deriving DecidableEq, Repr

structure Receipt where
  values : List Nat
  actions : List Action
  deriving DecidableEq, Repr

abbrev Call := Nat → Nat → List Nat → Option Receipt
abbrev Planner := Nat → Nat → Bool → Bool → Option (Nat × Nat × Nat)

def prepend (actions : List Action) (r : Receipt) : Receipt :=
  ⟨r.values,actions ++ r.actions⟩

/-- In quote_exact_in, direction is a signed argument. Test its original
    value before projecting it to the planner's unsigned bit. -/
def test (e : Inputs) (args : List Nat) (side : Option Int) (t : Table) (v : Expr) :=
  match side,v with
  | some x,.intEq (.arg 1) (.num n) => decide (x = Int.ofNat n)
  | _,_ => decide (eval e args t v ≠ 0)

def execute (e : Inputs) (call : Call) (args : List Nat) (side : Option Int) :
    Program → Table → Option Receipt
  | .abort _,_ => none
  | .done xs,t => some ⟨xs.map (eval e args t),[]⟩
  | .branch v yes no,t =>
    if test e args side t v then execute e call args side yes t
    else execute e call args side no t
  | .invoke pc dest xs next,t => do
    let r ← call pc dest (xs.map (eval e args t))
    guard (r.values.length = if dest = 7134 then 3 else 1)
    let rest ← execute e call args side next (put t pc r.values)
    return prepend r.actions rest
  | .fills handle next,t => do
    let rest ← execute e call args side next t
    return prepend [.fills (eval e args t handle)] rest
  | .send pc a b k q next,t => do
    let v := eval e args t
    let rest ← execute e call args side next t
    return prepend [.transfer pc (v a) (v b) (v k) (v q)] rest

def silent : Call := fun _ _ _ => none

def result (words : Nat × Nat × Nat) : Receipt :=
  ⟨[words.1,words.2.1,words.2.2],[]⟩

def planner (p : Planner) (args : List Nat) : Option Receipt :=
  match args with
  | [amount,minimum,full,base] =>
    if full ≤ 1 ∧ base ≤ 1 then (p amount minimum (decide (full = 1)) (decide (base = 1))).map result
    else none
  | _ => none

def helper (file : File) (e : Inputs) (args : List Nat) :=
  (extract file CodePoolMachine.move).bind fun code => execute e silent args none code e.scratch

def inner (file : File) (e : Inputs) (p : Planner) : Call
  | 6790,7134,args => planner p args
  | 6919,4257,args | 6936,4257,args => helper file e args
  | _,_,_ => none

def settle (file : File) (e : Inputs) (p : Planner) (args : List Nat) :=
  (extract file CodePoolABI.direction).bind fun code =>
    execute e (inner file e p) args none code e.scratch

def outer (file : File) (e : Inputs) (p : Planner) : Call
  | 4969,7134,args => planner p args
  | 7040,6758,args | 7085,6758,args | 7122,6758,args => settle file e p args
  | _,_,_ => none

def publicCall (file : File) (e : Inputs) (p : Planner) (m : Method) (args : List Nat)
    (side : Option Int) :=
  (extract file m.shape).bind fun code => execute e (outer file e p) args side code e.scratch

def view (file : File) (e : Inputs) (p : Planner) (amount : Nat) (side : Int)
    (minimum : Nat) (full : Bool) :=
  publicCall file e p .quoteView [amount,side.toNat,minimum,if full then 1 else 0] (some side)

def debit (file : File) (e : Inputs) (amount minimum : Nat) (full base : Bool)
    (remaining paid handle : Nat) :=
  (CodePoolFrame.extract file).bind fun code =>
    execute e silent [amount,minimum,if full then 1 else 0,if base then 1 else 0,
      remaining,paid,handle] none code e.scratch

theorem checked {f : File} (ok : CodePoolTable.Verified f)
    (e : Inputs) (p : Planner) (m : Method) (args : List Nat) (side : Option Int) :
    publicCall f e p m args side =
      execute e (outer f e p) args side (CodePoolTable.program m) e.scratch := by
  rw [publicCall,ok.publicAt,Option.bind_some]

end SoraSwap.CodePoolEval
