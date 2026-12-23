/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeQuoteEval

/-!
Evaluate the checked N3x leaf functions and private arithmetic calls.
The equalities quantify over all arguments and all initial scratch words.
-/
namespace SoraSwap.CodeQuoteHelpers
open CodeQuoteEval
open CodeQuoteTable (Verified program ensure)
open CodeImage (File)
open N3xExecution.Projection (Config Context Book)
open N3x (fee contribution)

variable {file : File} {n : Nat}

theorem exact_floor (q t : Nat) : Pricing.down q 1 t = q ↔ t ∣ q := by
  rw [Pricing.down,Nat.mul_one]
  exact ⟨fun h => h ▸ Nat.dvd_mul_left _ _,Nat.div_mul_cancel⟩

theorem ite_and {α : Type} (p q : Prop) [Decidable p] [Decidable q] (a b : α) :
    (if p ∧ q then a else b) = if p then (if q then a else b) else b := by
  by_cases h : p <;> simp [h]

theorem initialized (ok : Verified file) (e : Inputs) (d : Nat) :
    run file e (d+1) 26 [] = if e.field 4 = 1 then some [0] else none := by
  rw [unfoldRun (count := 0) ok _ (by decide) rfl]
  simp [program,CodeQuoteTable.initialized,ensure,execute,eval,equal_test]

theorem scale (ok : Verified file) (e : Inputs) (d a : Nat) :
    run file e (d+1) 136 [a] = if e.readable a then some [scaleOf e a] else none := by
  rw [unfoldRun (count := 1) ok _ (by decide) rfl]
  cases h : e.scale a <;>
    simp [program,CodeQuoteTable.scale,ensure,execute,eval,flag_test,scaleOf,h]

theorem charge (ok : Verified file) (e : Inputs) (d q rate sc : Nat) :
    run file e (d+1) 1304 [q,rate,sc] = some [fee q rate (tick sc)] := by
  rw [unfoldRun (count := 3) ok _ (by decide) rfl]
  rfl

theorem floorAt (ok : Verified file) (e : Inputs) (d q sc : Nat) :
    run file e (d+1) 1401 [q,sc] = some [Pricing.down q 1 (tick sc)] := by
  rw [unfoldRun (count := 2) ok _ (by decide) rfl]
  rfl

theorem gap (ok : Verified file) (e : Inputs) (d qty total target : Nat) :
    run file e (d+1) 3132 [qty,total,target] = some [N3x.gap qty total target] := by
  rw [unfoldRun (count := 3) ok _ (by decide) rfl]
  rfl

theorem units (ok : Verified file) (e : Inputs) (d q : Nat) :
    run file e (d+1) 3232 [q] = some [q] := by
  rw [unfoldRun (count := 1) ok _ (by decide) rfl]
  rfl

def largestGap (e : Inputs) (x y z : Nat) :=
  let total := x+y+z
  max (max (N3x.gap x total (e.field 63)) (N3x.gap y total (e.field 64))) (N3x.gap z total (e.field 65))

theorem largest (ok : Verified file) (e : Inputs) (d x y z : Nat) :
    run file e (d+2) 1909 [x,y,z] = some [largestGap e x y z] := by
  rw [unfoldRun (count := 3) ok _ (by decide) rfl]
  simp [program,CodeQuoteTable.largest,CodeQuoteTable.intSum,execute,eval,gap ok,apply_some,put,largestGap]

theorem leg (ok : Verified file) (e : Inputs) (d reserve q total sc rate : Nat) :
    let gross := Pricing.down (reserve*q) total (tick sc)
    run file e (d+2) 2750 [reserve,q,total,sc,rate] =
      some [contribution gross rate (tick sc),fee gross rate (tick sc)] := by
  intro gross
  rw [unfoldRun (count := 5) ok _ (by decide) rfl]
  simp [program,CodeQuoteTable.leg,execute,eval,charge ok,apply_some,put,gross,contribution]

theorem depositFee (ok : Verified file) (e : Inputs) (d q asset : Nat) :
    run file e (d+2) 1241 [q,asset] =
      if e.readable asset ∧ unitOf e asset ∣ q then some [fee q (e.field 50) (unitOf e asset)]
      else none := by
  rw [unfoldRun (count := 2) ok _ (by decide) rfl]
  rw [ite_and]
  simp [program,CodeQuoteTable.depositFee,ensure,execute,eval,scale ok,apply_if,
    floorAt ok,equal_test,exact_floor,charge ok,apply_some,put,unitOf]
  rfl

end SoraSwap.CodeQuoteHelpers
