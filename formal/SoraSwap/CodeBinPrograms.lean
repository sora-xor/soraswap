/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBinArithmetic

/-!
Link both scale calls, input tick guard, price evaluation and signed
fee check to the last arithmetic block. The contract looks up input
first. The source model looks up base first. The stable definition
function makes both observations agree even if either lookup fails.
-/
namespace SoraSwap.CodeBinPrograms
open CodeBinEval (execute run query args feeChecked scaleChecked Arguments Host Price)
open CodeBinTable (Verified valid program calculation)
open CodeBinArithmetic (payout calculated)
open CodeBinMachine (classify Program)
open CodeQuoteEval (eval equal_test lt_test tick put Table)
open CodeImage (File)

variable {file : File} {e : Host} {a : Arguments} {p : Price} {t : Table}

def convert (base : Bool) : Program :=
  .branch (.eq (.floor (.arg 2) (.result 768 0)) (.arg 2))
    (.price (.invoke 1027 77 (.arg 3) (calculation base))) (.abort 3)

def result (a : Arguments) (base : Bool) (p : Price) (ti tock : Nat) : Option Nat := do
  guard (Pricing.down a.amount 1 ti = a.amount)
  let price ← p a.binId a.binStep
  guard (0 ≤ a.feePips ∧ a.feePips < 1000000)
  return payout a base price ti tock

theorem convertBlock (ok : Verified file) (base : Bool) :
    execute file p e a (convert base) t =
      result a base p (tick (t 768 0)) (tick (t 794 0)) := by
  have amount : (args a)[2]?.getD 0 = a.amount := rfl
  simp only [convert,execute,eval,equal_test,amount,result,feeChecked ok,guard]
  split
  · simp only [Option.bind_eq_bind]
    cases price : p a.binId a.binStep with
    | none => rfl
    | some v =>
      simp only [Option.bind_some]
      split
      · rename_i h
        simp only [Option.bind_some,calculated h.1]
        rfl
      · rfl
  · rfl

def rounded (e : Host) (a : Arguments) (p : Price) (base : Bool) : Option Nat := do
  let s ← e.definition (e.field (if base then 14 else 15))
  let t ← e.definition (e.field (if base then 15 else 14))
  result a base p (SwapArithmetic.Projection.tick s) (SwapArithmetic.Projection.tick t)

theorem bothScales (ok : Verified file) (sc : CodeRouteTable.Verified file) (base : Bool) :
    execute file p e a (valid base) t = rounded e a p base := by
  change execute file p e a (.invoke 768 116 (.field (if base then 14 else 15))
    (.invoke 794 116 (.field (if base then 15 else 14)) (convert base))) t = _
  simp only [execute,eval,scaleChecked sc,convertBlock ok,rounded,Host.inputs]
  cases e.definition (e.field (if base then 14 else 15)) <;>
    cases e.definition (e.field (if base then 15 else 14)) <;> rfl

def reply (e : Host) (a : Arguments) (p : Price) : Option Nat :=
  if 0 < a.amount then
    if a.inputIsBase = 0 then rounded e a p false
    else if a.inputIsBase = 1 then rounded e a p true
    else none
  else none

theorem enter (next : Program) :
    execute file p e a (.branch (.lt (.num 0) (.arg 2)) next (.abort 3)) t =
      if 0 < a.amount then execute file p e a next t else none := by
  have amount : (args a)[2]?.getD 0 = a.amount := rfl
  rw [execute]
  simp only [eval,amount,lt_test,execute]

theorem bySide (ok : Verified file) (sc : CodeRouteTable.Verified file)
    (p : Price) (e : Host) (a : Arguments) (side : CodeBinMachine.Side) :
    execute file p e a (program side) e.scratch =
      if 0 < a.amount then
        match side with
        | .base => rounded e a p true
        | .quoteSide => rounded e a p false
        | .invalid => none
      else none := by
  cases side <;> simp only [program,enter,bothScales ok sc,execute]

theorem executed (ok : Verified file) (sc : CodeRouteTable.Verified file)
    (p : Price) (e : Host) (a : Arguments) :
    run file p e a = reply e a p := by
  rw [CodeBinEval.extracted ok,bySide ok sc]
  unfold reply classify
  by_cases zero : a.inputIsBase = 0
  · simp only [zero,ite_true]
  by_cases one : a.inputIsBase = 1
  · simp [one]
  · simp only [zero,one,ite_false]

def ordered (e : Host) (a : Arguments) (p : Price) : Option Nat := do
  guard (0 < a.amount ∧ (a.inputIsBase = 0 ∨ a.inputIsBase = 1))
  let base := decide (a.inputIsBase = 1)
  let first ← e.definition (e.field 14)
  let second ← e.definition (e.field 15)
  result a base p (SwapArithmetic.Projection.tick (if base then first else second))
    (SwapArithmetic.Projection.tick (if base then second else first))

theorem commute {α : Type} (x y : Option α) (f : α → α → Option Nat) :
    x.bind (fun a => y.bind (fun b => f a b)) = y.bind (fun b => x.bind (fun a => f a b)) := by
  cases x <;> cases y <;> rfl

theorem order (e : Host) (a : Arguments) (p : Price) :
    reply e a p = ordered e a p := by
  have failureEq : (failure : Option Unit) = none := rfl
  by_cases pos : 0 < a.amount
  · by_cases zero : a.inputIsBase = 0
    · simp [reply,zero,pos,ordered,guard,rounded]
      exact commute _ _ (fun s t => result a false p
        (SwapArithmetic.Projection.tick s) (SwapArithmetic.Projection.tick t))
    by_cases one : a.inputIsBase = 1
    · simp [reply,one,pos,ordered,guard,rounded]
    simp [reply,pos,zero,one,ordered,guard,failureEq]
  · simp [reply,pos,ordered,guard,failureEq]

theorem projected (e : Host) (a : Arguments) :
    reply e a BinPrice.price = RouteBinQuote.quoteBin (query e a) := by
  rw [order]
  rfl

theorem refines (ok : Verified file) (sc : CodeRouteTable.Verified file)
    (price : ∀ id step, p id step = BinPrice.price id step) (e : Host) (a : Arguments) :
    run file p e a = RouteBinQuote.quoteBin (query e a) := by
  rw [executed ok sc,funext fun id => funext (price id),projected]

end SoraSwap.CodeBinPrograms
