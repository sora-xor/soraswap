/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRouteTable
import SoraSwap.CodeQuoteHelpers

/-!
Evaluate the extracted router on decoded words. A child may reject
or return any quantity. Keep the actual child arguments, both asset
instructions and the history call in one ordered trace. Rejection
produces no committed trace. The record helper is linked separately.
-/
namespace SoraSwap.CodeRouteEval
open CodeImage (File)
open CodeQuoteEval (Inputs Table eval put unitOf scaleOf)
open CodeRouteTable (Verified program Method)
open CodeRouteMachine (Program extract)

inductive Action where
  | move (pc src dst asset quantity : Nat)
  | child (pc descriptor receiver : Nat) (args : List Nat) (paid : Nat)
  | record (pc : Nat) (args : List Nat)
  deriving DecidableEq, Repr

structure Receipt where
  result : Nat
  actions : List Action
  deriving DecidableEq, Repr

abbrev Answer := Nat → Nat → Nat → List Nat → Option Nat
abbrev Call := Nat → Nat → List Nat → Option Receipt

def prepend (actions : List Action) (r : Receipt) : Receipt :=
  ⟨r.result,actions ++ r.actions⟩

def execute (e : Inputs) (answer : Answer) (call : Call) (args : List Nat) :
    Program → Table → Option Receipt
  | .abort,_ => none
  | .done x,t => some ⟨eval e args t x,[]⟩
  | .branch test yes no,t =>
    if eval e args t test ≠ 0 then execute e answer call args yes t
    else execute e answer call args no t
  | .invoke pc dst xs next,t => do
    let r ← call pc dst (xs.map (eval e args t))
    let rest ← execute e answer call args next (put t pc [r.result])
    return prepend r.actions rest
  | .transfer pc a b k q next,t => do
    let v := eval e args t
    let rest ← execute e answer call args next t
    return prepend [.move pc (v a) (v b) (v k) (v q)] rest
  | .pool pc d address xs next,t => do
    let receiver := eval e args t address
    let params := xs.map (eval e args t)
    let paid ← answer pc d receiver params
    let rest ← execute e answer call args next (put t pc [paid])
    return prepend [.child pc d receiver params paid] rest

def run (file : File) (e : Inputs) (answer : Answer) : Nat → Call
  | 0,_,_,_ => none
  | depth+1,site,pc,args => do
    let shape ← CodeRouteMachine.shape pc
    guard (args.length = shape.args)
    if pc = 1269 then return ⟨0,[.record site args]⟩
    let body ← extract file pc
    execute e answer (run file e answer depth) args body e.scratch

variable {f : File} {site : Nat} {shape : CodeQuoteIR.Shape} {args : List Nat}
  {e : Inputs} {answer : Answer}

theorem unfoldRun (ok : Verified f) (depth : Nat)
    (mem : shape ∈ CodeRouteMachine.functions)
    (size : args.length = shape.args) :
    run f e answer (depth+1) site shape.root args =
      execute e answer (run f e answer depth) args (program shape.root) e.scratch := by
  have all : CodeRouteMachine.functions.all (fun a =>
      decide (CodeRouteMachine.shape a.root = some a ∧ a.root ≠ 1269)) = true := by decide +kernel
  obtain ⟨found,other⟩ := of_decide_eq_true (List.all_eq_true.mp all shape mem)
  simp [run,found,other,size,(ok.programs shape mem).2,guard]

theorem scale (ok : Verified f) (e : Inputs) (answer : Answer) (d site asset : Nat) :
    run f e answer (d+1) site 116 [asset] =
      if e.readable asset then some ⟨scaleOf e asset,[]⟩ else none := by
  rw [unfoldRun (shape := ⟨116,48,1,1⟩) ok _ (by decide) rfl]
  cases h : e.scale asset <;>
    simp [program,CodeRouteTable.scale,execute,eval,CodeQuoteEval.flag_test,scaleOf,h]

def input (e : Inputs) (base : Bool) := e.field (if base then 14 else 15)

def Allowed (e : Inputs) (amount side : Nat) :=
  e.field 12 = 0 ∧ 0 < amount ∧ (side = 0 ∨ side = 1) ∧
  e.readable (input e (decide (side = 1))) = true ∧
  unitOf e (input e (decide (side = 1))) ∣ amount

instance (e : Inputs) (amount side : Nat) : Decidable (Allowed e amount side) := by
  unfold Allowed; infer_instance

theorem validation (ok : Verified f) (e : Inputs) (answer : Answer) (d site amount side : Nat) :
    run f e answer (d+2) site 2101 [amount,side] =
      if Allowed e amount side then some ⟨0,[]⟩ else none := by
  rw [unfoldRun (shape := ⟨2101,80,2,1⟩) ok (d+1) (by decide) rfl]
  by_cases z : side = 0
  · subst side
    cases h : e.readable (e.field 15) <;>
      simp [program,CodeRouteTable.validate,CodeRouteTable.direction,CodeRouteTable.checkScale,
        execute,eval,CodeQuoteEval.equal_test,CodeQuoteEval.lt_test,scale ok,Allowed,input,
        CodeQuoteHelpers.exact_floor,put,unitOf,prepend,h,CodeQuoteHelpers.ite_and] <;> (repeat' split) <;> rfl
  by_cases o : side = 1
  · subst side
    cases h : e.readable (e.field 14) <;>
      simp [program,CodeRouteTable.validate,CodeRouteTable.direction,CodeRouteTable.checkScale,
        execute,eval,CodeQuoteEval.equal_test,CodeQuoteEval.lt_test,scale ok,Allowed,input,
        CodeQuoteHelpers.exact_floor,put,unitOf,prepend,h,CodeQuoteHelpers.ite_and] <;> (repeat' split) <;> rfl
  simp [program,CodeRouteTable.validate,CodeRouteTable.direction,execute,eval,
    CodeQuoteEval.equal_test,CodeQuoteEval.lt_test,z,o,Allowed]

end SoraSwap.CodeRouteEval
