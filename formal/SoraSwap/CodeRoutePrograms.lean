/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRouteEval

/-!
Closed forms for every router outcome. These equalities make no
assumption about the response at a pool call or the initial scratch words.
-/
namespace SoraSwap.CodeRoutePrograms
open CodeRouteEval
open CodeQuoteEval (Inputs eval put equal_test)
open CodeRouteTable (Method Verified program)
open CodeImage (File)

def code (b : Bool) := if b then 1 else 0

/-- Only equality to zero and one is observed before rejection.
    Negative directions must not be clamped to zero. -/
def encode (x : Int) := if x < 0 then 2 else x.toNat

theorem encode_tests (x : Int) :
    (encode x = 0 ↔ x = 0) ∧ (encode x = 1 ↔ x = 1) := by
  unfold encode
  split <;> omega

def side (m : Method) (x : Int) :=
  match m with
  | .base => 1
  | .quoteSide => 0
  | _ => encode x

def args (m : Method) (q : Nat) (x : Int) (limit : Nat) :=
  match m with
  | .base | .quoteSide => [q,limit]
  | _ => [q,encode x,limit]

def request (direct base : Bool) (q limit : Nat) :=
  if direct then [q,code base,limit,1] else [q,limit]

def pc (direct base : Bool) := if direct then 1252 else CodeSwap.swap base
def descriptor (direct base : Bool) := if direct then 46 else if base then 50 else 52

def response (e : Inputs) (a : Answer) (direct base : Bool) (q limit : Nat) :=
  a (pc direct base) (descriptor direct base) (e.field 18) (request direct base q limit)

def expected (e : Inputs) (direct base : Bool) (q limit paid : Nat) : Receipt :=
  let child := Action.child (pc direct base) (descriptor direct base) (e.field 18)
    (request direct base q limit) paid
  if direct then ⟨paid,[child]⟩ else
  ⟨paid,[.move (CodeSwap.debit base).pc (e.field 0) (e.field 16) (input e base) q,
    child,.move (CodeSwap.credit base).pc (e.field 16) (e.field 0) (input e (!base)) paid,
    .record (if base then 1645 else 1752) [e.field 0,code base,q,paid,limit]]⟩

def spec (e : Inputs) (a : Answer) (direct : Bool) (q dir limit : Nat) : Option Receipt :=
  if Allowed e q dir then
    let base := decide (dir = 1)
    (response e a direct base q limit).map (expected e direct base q limit)
  else none

def stage (file : File) (e : Inputs) (a : Answer) (d : Nat)
    (m : Method) (q : Nat) (x : Int) (limit : Nat) :=
  run file e a (d+4) 0 m.pc (args m q x limit)

variable {file : File} {e : Inputs} {a : Answer} {d q dir limit site : Nat}

theorem record (d site i b q paid limit : Nat) :
    run file e a (d+1) site 1269 [i,b,q,paid,limit] =
      some ⟨0,[.record site [i,b,q,paid,limit]]⟩ := by
  rfl

theorem routed (ok : Verified file) :
    run file e a (d+3) site 1513 [q,dir,limit] = spec e a false q dir limit := by
  rw [unfoldRun (shape := ⟨1513,144,3,1⟩) ok (d+2) (by decide) rfl]
  by_cases valid : Allowed e q dir
  · rcases valid.2.2.1 with rfl | rfl
    · cases h : a 1704 52 (e.field 18) [q,limit] <;>
        simp [program,CodeRouteTable.route,CodeRouteTable.direction,CodeRouteTable.leg,
          execute,eval,equal_test,validation ok,valid,spec,expected,response,pc,descriptor,
          request,CodeSwap.swap,CodeSwap.debit,CodeSwap.credit,record,put,prepend,input,code,h]
    · cases h : a 1597 50 (e.field 18) [q,limit] <;>
        simp [program,CodeRouteTable.route,CodeRouteTable.direction,CodeRouteTable.leg,
          execute,eval,equal_test,validation ok,valid,spec,expected,response,pc,descriptor,
          request,CodeSwap.swap,CodeSwap.debit,CodeSwap.credit,record,put,prepend,input,code,h]
  simp [program,CodeRouteTable.route,execute,eval,validation ok,valid,spec]

theorem quoted (ok : Verified file) :
    run file e a (d+3) site 1209 [q,dir,limit] = spec e a true q dir limit := by
  rw [unfoldRun (shape := ⟨1209,112,3,1⟩) ok (d+2) (by decide) rfl]
  by_cases valid : Allowed e q dir
  · have b : code (decide (dir = 1)) = dir := by
      rcases valid.2.2.1 with rfl | rfl <;> rfl
    cases h : a 1252 46 (e.field 18) [q,dir,limit,1] <;>
      simp [program,CodeRouteTable.direct,execute,eval,validation ok,valid,spec,expected,response,
        pc,descriptor,request,b,put,prepend,h]
  simp [program,CodeRouteTable.direct,execute,eval,validation ok,valid,spec]

theorem wrapper (r : Option Receipt) :
    (r.bind fun x => some (prepend x.actions ⟨x.result,[]⟩)) = r := by
  cases r <;> simp [prepend]

theorem refinement (ok : Verified file) (m : Method) (x : Int) :
    stage file e a d m q x limit = spec e a (decide (m = .direct)) q (side m x) limit := by
  cases m with
  | direct => exact quoted (d := d+1) ok
  | base =>
    simp only [stage,Method.pc,args]
    rw [unfoldRun (shape := ⟨1444,64,2,1⟩) ok (d+3) (by decide) rfl]
    simp [program,CodeRouteTable.wrap,execute,eval,routed ok,put,side,wrapper]
  | quoteSide =>
    simp only [stage,Method.pc,args]
    rw [unfoldRun (shape := ⟨1467,64,2,1⟩) ok (d+3) (by decide) rfl]
    simp [program,CodeRouteTable.wrap,execute,eval,routed ok,put,side,wrapper]
  | swap =>
    simp only [stage,Method.pc,args]
    rw [unfoldRun (shape := ⟨1490,64,3,1⟩) ok (d+3) (by decide) rfl]
    simp [program,CodeRouteTable.wrap,execute,eval,routed ok,put,side,wrapper]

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

end SoraSwap.CodeRoutePrograms
