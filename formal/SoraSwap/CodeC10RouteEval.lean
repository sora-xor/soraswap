/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10RouteTable
import SoraSwap.CodeRoutePrograms

/-!
The decoded router has exactly the specified successful actions for every
quantity, direction, limit and pool response. A rejected check or pool call
has no successful receipt. Recording is modeled at the private ABI boundary.
-/
namespace SoraSwap.CodeC10RouteEval
open CodeImage (File)
open CodeQuoteEval (Inputs eval put unitOf scaleOf equal_test)
open CodeC10RouteTable (Verified program)
open CodeRouteTable (Method)
open CodeC10Router (extract)
open CodeRouteEval (Action Receipt Answer Call Allowed input execute prepend)
open CodeRoutePrograms (encode code args request side wrapper encode_tests)

def run (file : File) (e : Inputs) (answer : Answer) : Nat → Call
  | 0,_,_,_ => none
  | depth+1,site,pc,args => do
    let shape ← CodeC10Router.shape pc
    guard (args.length = shape.args)
    if pc = 1215 then return ⟨0,[.record site args]⟩
    let body ← extract file pc
    execute e answer (run file e answer depth) args body e.scratch

variable {f : File} {site : Nat} {shape : CodeQuoteIR.Shape} {args : List Nat}
  {e : Inputs} {answer : Answer}

theorem unfoldRun (ok : Verified f) (depth : Nat)
    (mem : shape ∈ CodeC10Router.functions)
    (size : args.length = shape.args) :
    run f e answer (depth+1) site shape.root args =
      execute e answer (run f e answer depth) args (program shape.root) e.scratch := by
  have all : CodeC10Router.functions.all (fun a =>
      decide (CodeC10Router.shape a.root = some a ∧ a.root ≠ 1215)) = true := by decide +kernel
  obtain ⟨found,other⟩ := of_decide_eq_true (List.all_eq_true.mp all shape mem)
  simp [run,found,other,size,(ok.programs shape mem).2,guard]

theorem scale (ok : Verified f) (e : Inputs) (answer : Answer) (d site asset : Nat) :
    run f e answer (d+1) site 116 [asset] =
      if e.readable asset then some ⟨scaleOf e asset,[]⟩ else none := by
  rw [unfoldRun (shape := ⟨116,48,1,1⟩) ok _ (by decide) rfl]
  cases h : e.scale asset <;>
    simp [program,CodeRouteTable.scale,execute,eval,CodeQuoteEval.flag_test,scaleOf,h]

theorem validation (ok : Verified f) (e : Inputs) (answer : Answer) (d site amount side : Nat) :
    run f e answer (d+2) site 2027 [amount,side] =
      if Allowed e amount side then some ⟨0,[]⟩ else none := by
  rw [unfoldRun (shape := ⟨2027,80,2,1⟩) ok (d+1) (by decide) rfl]
  by_cases z : side = 0
  · subst side
    cases h : e.readable (e.field 15) <;>
      simp [program,CodeC10RouteTable.validate,CodeRouteTable.direction,CodeC10RouteTable.checkScale,
        execute,eval,CodeQuoteEval.equal_test,CodeQuoteEval.lt_test,scale ok,Allowed,input,
        CodeQuoteHelpers.exact_floor,put,unitOf,prepend,h,CodeQuoteHelpers.ite_and] <;> (repeat' split) <;> rfl
  by_cases o : side = 1
  · subst side
    cases h : e.readable (e.field 14) <;>
      simp [program,CodeC10RouteTable.validate,CodeRouteTable.direction,CodeC10RouteTable.checkScale,
        execute,eval,CodeQuoteEval.equal_test,CodeQuoteEval.lt_test,scale ok,Allowed,input,
        CodeQuoteHelpers.exact_floor,put,unitOf,prepend,h,CodeQuoteHelpers.ite_and] <;> (repeat' split) <;> rfl
  simp [program,CodeC10RouteTable.validate,CodeRouteTable.direction,execute,eval,
    CodeQuoteEval.equal_test,CodeQuoteEval.lt_test,z,o,Allowed]

def pc (direct base : Bool) := if direct then 1198 else CodeC10RouteTable.swap base
def descriptor (direct base : Bool) := if direct then 39 else if base then 41 else 43

def response (e : Inputs) (a : Answer) (direct base : Bool) (q limit : Nat) :=
  a (pc direct base) (descriptor direct base) (e.field 18) (request direct base q limit)

def expected (e : Inputs) (direct base : Bool) (q limit paid : Nat) : Receipt :=
  let child := Action.child (pc direct base) (descriptor direct base) (e.field 18)
    (request direct base q limit) paid
  if direct then ⟨paid,[child]⟩ else
  ⟨paid,[.move (CodeC10RouteTable.debit base) (e.field 0) (e.field 16) (input e base) q,
    child,.move (CodeC10RouteTable.credit base) (e.field 16) (e.field 0) (input e (!base)) paid,
    .record (if base then 1584 else 1687) [e.field 0,code base,q,paid,limit]]⟩

def spec (e : Inputs) (a : Answer) (direct : Bool) (q dir limit : Nat) : Option Receipt :=
  if Allowed e q dir then
    let base := decide (dir = 1)
    (response e a direct base q limit).map (expected e direct base q limit)
  else none

def stage (file : File) (e : Inputs) (a : Answer) (d : Nat)
    (m : Method) (q : Nat) (x : Int) (limit : Nat) :=
  run file e a (d+4) 0 (CodeC10RouteTable.pc m) (CodeRoutePrograms.args m q x limit)

variable {file : File} {e : Inputs} {a : Answer} {d q dir limit site : Nat}

theorem record (d site i b q paid limit : Nat) :
    run file e a (d+1) site 1215 [i,b,q,paid,limit] =
      some ⟨0,[.record site [i,b,q,paid,limit]]⟩ := by
  rfl

theorem routed (ok : Verified file) :
    run file e a (d+3) site 1459 [q,dir,limit] = spec e a false q dir limit := by
  rw [unfoldRun (shape := ⟨1459,144,3,1⟩) ok (d+2) (by decide) rfl]
  by_cases valid : Allowed e q dir
  · rcases valid.2.2.1 with rfl | rfl
    · cases h : a 1642 43 (e.field 18) [q,limit] <;>
        simp [program,CodeC10RouteTable.route,CodeRouteTable.direction,CodeC10RouteTable.leg,
          execute,eval,equal_test,validation ok,valid,spec,expected,response,pc,descriptor,
          request,CodeC10RouteTable.swap,CodeC10RouteTable.debit,CodeC10RouteTable.credit,record,put,prepend,input,code,h]
    · cases h : a 1539 41 (e.field 18) [q,limit] <;>
        simp [program,CodeC10RouteTable.route,CodeRouteTable.direction,CodeC10RouteTable.leg,
          execute,eval,equal_test,validation ok,valid,spec,expected,response,pc,descriptor,
          request,CodeC10RouteTable.swap,CodeC10RouteTable.debit,CodeC10RouteTable.credit,record,put,prepend,input,code,h]
  simp [program,CodeC10RouteTable.route,execute,eval,validation ok,valid,spec]

theorem quoted (ok : Verified file) :
    run file e a (d+3) site 1155 [q,dir,limit] = spec e a true q dir limit := by
  rw [unfoldRun (shape := ⟨1155,112,3,1⟩) ok (d+2) (by decide) rfl]
  by_cases valid : Allowed e q dir
  · have b : code (decide (dir = 1)) = dir := by
      rcases valid.2.2.1 with rfl | rfl <;> rfl
    cases h : a 1198 39 (e.field 18) [q,dir,limit,1] <;>
      simp [program,CodeC10RouteTable.direct,execute,eval,validation ok,valid,spec,expected,response,
        pc,descriptor,request,b,put,prepend,h]
  simp [program,CodeC10RouteTable.direct,execute,eval,validation ok,valid,spec]

theorem refinement (ok : Verified file) (m : Method) (x : Int) :
    stage file e a d m q x limit = spec e a (decide (m = .direct)) q (side m x) limit := by
  cases m with
  | direct => exact quoted (d := d+1) ok
  | base =>
    simp only [stage,CodeC10RouteTable.pc,CodeRoutePrograms.args]
    rw [unfoldRun (shape := ⟨1390,64,2,1⟩) ok (d+3) (by decide) rfl]
    simp [program,CodeC10RouteTable.wrap,execute,eval,routed ok,put,side,wrapper]
  | quoteSide =>
    simp only [stage,CodeC10RouteTable.pc,CodeRoutePrograms.args]
    rw [unfoldRun (shape := ⟨1413,64,2,1⟩) ok (d+3) (by decide) rfl]
    simp [program,CodeC10RouteTable.wrap,execute,eval,routed ok,put,side,wrapper]
  | swap =>
    simp only [stage,CodeC10RouteTable.pc,CodeRoutePrograms.args]
    rw [unfoldRun (shape := ⟨1436,64,3,1⟩) ok (d+3) (by decide) rfl]
    simp [program,CodeC10RouteTable.wrap,execute,eval,routed ok,put,side,wrapper]

theorem invalid (ok : Verified file) (m : Method) (x : Int)
    (bad : ¬ Allowed e q (side m x)) :
    stage file e a d m q x limit = none := by
  rw [refinement ok,spec,ite_eq_right bad]

theorem signed_reject (ok : Verified file) (x : Int) (z : x ≠ 0) (o : x ≠ 1) :
    stage file e a d .swap q x limit = none ∧ stage file e a d .direct q x limit = none := by
  have bad : ¬ Allowed e q (encode x) := by
    intro h
    exact h.2.2.1.elim (fun eq => z ((encode_tests x).1.mp eq))
      (fun eq => o ((encode_tests x).2.mp eq))
  exact ⟨invalid ok _ _ bad,invalid ok _ _ bad⟩

end SoraSwap.CodeC10RouteEval
