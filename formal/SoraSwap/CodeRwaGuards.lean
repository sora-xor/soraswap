/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaDecode

/-!
Replay each reached comparison on the actual actor, inputs, clock and
record fields. Operand evaluation does not inspect the symbolic path.
Only reached guards matter, including the first guard that fails.
-/
namespace SoraSwap.CodeRwaGuards
open CodeRwaMachine (Path Cell Event comparison)
open CodeRwaSelect (Encoding select)
open CodeRwaSpec (spec)
open CodeRwaDecode (account frame value)
open Redemption (Config State Action)

variable {n m : Nat}

def numeric (code x y : Nat) : Option Bool :=
  match code with
  | 0x1010a => some (decide (x = y))
  | 0x1010d | 0x1014d => some (decide (x ≤ y))
  | 0x1010f | 0x1014f => some (decide (y ≤ x))
  | 0x1012b | 0x1014e => some (decide (y < x))
  | _ => none

def number (z : Encoding) (c : Config n) (s : State n m) (actor : Fin n)
    (slot : Nat) (op : Action m) : Cell → Option Nat
  | .lit 22 | .lit 23 => some 0
  | .lit 47 => some 1000000
  | .price => match op with
    | .report p _ _ => some p
    | _ => none
  | .total => match op with
    | .report _ t _ => some t
    | _ => none
  | .status => match op with
    | .report _ _ h => some h
    | _ => none
  | .period => match op with
    | .window w => some w
    | _ => none
  | .field 10 => (frame c s actor op).row.map (·.status)
  | .field 29 => some s.status
  | .field 34 => (frame c s actor op).row.map (·.deadline)
  | cell => value z s slot (frame c s actor op) cell

def concrete (z : Encoding) (c : Config n) (s : State n m) (actor : Fin n)
    (slot : Nat) (op : Action m) (code : Nat) (lhs rhs : Cell) : Option Bool := do
  if code = 0x5f then
    let read := account (frame c s actor op)
    let x ← read lhs
    let y ← read rhs
    return decide (x = y)
  else
    let read := number z c s actor slot op
    numeric code (← read lhs) (← read rhs)

def input (price total : Nat) : Cell → Option Nat
  | .price => some price
  | .total => some total
  | .lit 22 | .lit 23 => some 0
  | _ => none

def issuance (price total code : Nat) (lhs rhs : Cell) : Option Bool := do
  numeric code (← input price total lhs) (← input price total rhs)

private def check (p : Path) (read : Nat → Cell → Cell → Option Bool) : Event → Bool
  | .test code lhs rhs =>
    match comparison p code lhs rhs with
    | some answer => decide (read code lhs rhs = some answer)
    | none => false
  | _ => true

private def valid (p : Path) (read : Nat → Cell → Cell → Option Bool) :=
  (spec p).log.all (check p read)

private theorem agree {p : Path} {read : Nat → Cell → Cell → Option Bool}
    (ok : valid p read = true) {code : Nat} {lhs rhs : Cell}
    (hit : Event.test code lhs rhs ∈ (spec p).log) :
    ∃ answer, comparison p code lhs rhs = some answer ∧ read code lhs rhs = some answer := by
  have h := List.all_eq_true.mp ok _ hit
  cases result : comparison p code lhs rhs with
  | none => simp [check,result] at h
  | some answer => exact ⟨_,rfl,by simpa [check,result] using h⟩

set_option maxHeartbeats 2000000

private theorem issue_all (taken : Bool) (price total : Nat) :
    valid (CodeRwaSelect.issue taken price total) (issuance price total) = true := by
  unfold CodeRwaSelect.issue
  repeat' split
  all_goals simp [valid,spec,CodeRwaSpec.abort,CodeRwaSpec.success,CodeRwaSpec.issue,check,
    comparison,issuance,input,numeric]
  all_goals grind

variable {z : Encoding} {c : Config n} {s : State n m} {actor : Fin n}
  {slot : Nat} {op : Action m} {code : Nat} {lhs rhs : Cell}

private theorem report (price total status : Nat) :
    valid (CodeRwaSelect.report c s actor price total status)
      (concrete z c s actor slot (.report price total status)) = true := by
  unfold CodeRwaSelect.report
  repeat' split
  all_goals simp [valid,spec,CodeRwaSpec.abort,CodeRwaSpec.success,CodeRwaSpec.report,
    CodeRwaSpec.controller,check,comparison,concrete,number,value,frame,account,numeric]
  all_goals grind

private theorem window (period : Nat) :
    valid (CodeRwaSelect.window c actor period)
      (concrete z c s actor slot (.window period)) = true := by
  unfold CodeRwaSelect.window
  repeat' split
  all_goals simp [valid,spec,CodeRwaSpec.abort,CodeRwaSpec.success,CodeRwaSpec.window,
    CodeRwaSpec.controller,check,comparison,concrete,number,value,frame,account,numeric]
  all_goals grind

private theorem cancellation (i : Fin m) :
    valid (CodeRwaSelect.cancel s actor i)
      (concrete z c s actor slot (.cancel i)) = true := by
  unfold CodeRwaSelect.cancel
  cases found : s.ticket i <;> simp only
  all_goals repeat' split
  all_goals simp [valid,spec,CodeRwaSpec.abort,CodeRwaSpec.success,CodeRwaSpec.cancel,
    CodeRwaSpec.locate,CodeRwaSpec.deduct,CodeRwaSpec.transfer,check,comparison,concrete,
    number,value,frame,account,numeric,CodeRwaDecode.quantity,found]
  all_goals grind

private theorem settlement (i : Fin m) :
    valid (CodeRwaSelect.settle c s actor slot i)
      (concrete z c s actor slot (.settle i)) = true := by
  unfold CodeRwaSelect.settle
  cases found : s.ticket i <;> simp only
  all_goals repeat' split
  all_goals simp [valid,spec,CodeRwaSpec.abort,CodeRwaSpec.settle,
    CodeRwaSpec.locate,CodeRwaSpec.controller,CodeRwaSpec.deduct,CodeRwaSpec.transfer,
    check,comparison,concrete,number,value,frame,account,numeric,CodeRwaDecode.quantity,found]
  all_goals grind

private theorem request (i : Fin m) (qty : Nat) :
    valid (CodeRwaSelect.request z s i qty)
      (concrete z c s actor slot (.request i qty 0)) = true := by
  unfold CodeRwaSelect.request
  repeat' split
  all_goals simp [valid,spec,CodeRwaSpec.abort,CodeRwaSpec.request,CodeRwaSpec.success,
    CodeRwaSpec.transfer,check,comparison,concrete,number,value,frame,numeric,
    CodeRwaDecode.quantity,Path.scale,guard]
  all_goals grind

theorem selected (hit : Event.test code lhs rhs ∈ (spec (select z c s actor slot op)).log) :
    ∃ answer, comparison (select z c s actor slot op) code lhs rhs = some answer ∧
      concrete z c s actor slot op code lhs rhs = some answer := by
  refine agree ?_ hit
  cases op with
  | report p t h => exact report p t h
  | window period => exact window period
  | request i q => exact request i q
  | settle i => exact settlement i
  | cancel i => exact cancellation i

theorem issued {taken : Bool} {price total : Nat}
    (hit : Event.test code lhs rhs ∈ (spec (CodeRwaSelect.issue taken price total)).log) :
    ∃ answer, comparison (CodeRwaSelect.issue taken price total) code lhs rhs = some answer ∧
      issuance price total code lhs rhs = some answer :=
  agree (issue_all taken price total) hit

end SoraSwap.CodeRwaGuards
