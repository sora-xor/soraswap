/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeQuoteHelpers

/-!
Closed forms for both multi-result quote functions. Prove the guards
and the returned fees together, including the empty-basket branch.
-/
namespace SoraSwap.CodeQuoteTerms
open CodeQuoteEval CodeQuoteHelpers
open CodeQuoteTable (Verified program ensure)
open CodeImage (File)
open N3x (fee contribution)

variable {file : File}

def gross (e : Inputs) (q k i : Nat) :=
  Pricing.down (e.field k*q) (e.field 2) (unitOf e (e.field i))

def payout (e : Inputs) (q k i : Nat) :=
  contribution (gross e q k i) (e.field 62) (unitOf e (e.field i))

def chargeOut (e : Inputs) (q k i : Nat) :=
  fee (gross e q k i) (e.field 62) (unitOf e (e.field i))

def outputs (e : Inputs) (q : Nat) :=
  [payout e q 27 24,payout e q 28 25,payout e q 29 26,
    chargeOut e q 27 24,chargeOut e q 28 25,chargeOut e q 29 26]

theorem redemption (ok : Verified file) (e : Inputs) (d q : Nat) :
    run file e (d+3) 2821 [q] =
      if e.field 4 = 1 ∧ 0 < e.field 2 ∧ 0 < q ∧ q ≤ e.field 2 ∧
          e.readable (e.field 22) ∧ unitOf e (e.field 22) ∣ q ∧
          e.readable (e.field 24) ∧ e.readable (e.field 25) ∧ e.readable (e.field 26)
      then some (outputs e q) else none := by
  rw [unfoldRun (count := 1) ok _ (by decide) rfl]
  simp only [ite_and]
  simp +instances [program,CodeQuoteTable.redemption,ensure,execute,eval,initialized ok,
    apply_if,apply_some,lt_test,le_test,equal_test,scale ok,floorAt ok,leg ok,put,exact_floor,unitOf]
  rfl

open CodeQuoteIR (Expr)

def first := Expr.sub (.arg 0) (.result 2110 0)
def second := Expr.sub (.arg 1) (.result 2131 0)
def third := Expr.sub (.arg 2) (.result 2152 0)

def proceeds (e : Inputs) (x y z a b c : Nat) :=
  [Pricing.down (x-a + (y-b) + (z-c)) 1 (unitOf e (e.field 22)),a,b,c]

theorem finish (ok : Verified file) (e : Inputs) (d x y z : Nat) (t : Table) :
    execute e (run file e (d+2)) [x,y,z] (CodeQuoteTable.finish first second third) t =
      if e.readable (e.field 22)
      then some (proceeds e x y z (t 2110 0) (t 2131 0) (t 2152 0)) else none := by
  simp [CodeQuoteTable.finish,CodeQuoteTable.sum,first,second,third,execute,eval,
    scale ok,apply_if,apply_some,floorAt ok,put]
  rfl

def inside (e : Inputs) (a b c : Nat) :=
  let x := e.field 27
  let y := e.field 28
  let z := e.field 29
  let before := x+y+z
  let after := x+a+(y+b)+(z+c)
  let distance := largestGap e (x+a) (y+b) (z+c)
  if distance ≤ e.field 66 * after then true
  else if before = 0 then false
  else decide (distance * before ≤ largestGap e x y z * after)

theorem allowed (p q r : Prop) [Decidable p] [Decidable q] [Decidable r]
    (v : Option (List Nat)) :
    (if p then v else if q then none else if r then v else none) =
    if (if p then true else if q then false else decide r) then v else none := by
  by_cases h : p <;> by_cases k : q <;> simp [h,k]

theorem target (ok : Verified file) (e : Inputs) (d x y z : Nat) (t : Table) :
    execute e (run file e (d+2)) [x,y,z] (CodeQuoteTable.target first second third) t =
      if inside e (x-t 2110 0) (y-t 2131 0) (z-t 2152 0) ∧ e.readable (e.field 22)
      then some (proceeds e x y z (t 2110 0) (t 2131 0) (t 2152 0)) else none := by
  rw [ite_and]
  simp +instances [CodeQuoteTable.target,ensure,CodeQuoteTable.intSum,execute,units ok,
    largest ok,apply_some,finish ok,eval,le_test,equal_test,put]
  simp +instances [first,second,third,eval,put]
  simp +instances [inside,allowed]

def tax (e : Inputs) (q i : Nat) := fee q (e.field 50) (unitOf e (e.field i))
def net (e : Inputs) (q i : Nat) := q - tax e q i
def minted (e : Inputs) (x y z : Nat) :=
  proceeds e x y z (tax e x 24) (tax e y 25) (tax e z 26)

theorem issuance (ok : Verified file) (e : Inputs) (d x y z : Nat) :
    run file e (d+3) 2038 [x,y,z] =
      if e.field 4 = 1 ∧
          (e.readable (e.field 24) ∧ unitOf e (e.field 24) ∣ x) ∧
          (e.readable (e.field 25) ∧ unitOf e (e.field 25) ∣ y) ∧
          (e.readable (e.field 26) ∧ unitOf e (e.field 26) ∣ z) ∧
          x ≤ N3x.cap ∧ y ≤ N3x.cap ∧ z ≤ N3x.cap ∧
          e.field 27 + e.field 28 + e.field 29 + net e x 24 + net e y 25 + net e z 26 ≤ N3x.cap ∧
          inside e (net e x 24) (net e y 25) (net e z 26) ∧ e.readable (e.field 22)
      then some (minted e x y z) else none := by
  rw [unfoldRun (count := 3) ok _ (by decide) rfl]
  simp +instances [program,CodeQuoteTable.mint,ensure,CodeQuoteTable.sum,execute,eval,
    initialized ok,depositFee ok,apply_if,apply_some,put,le_test,← first.eq_def,← second.eq_def,
    ← third.eq_def,target ok,← ite_and]
  rfl

end SoraSwap.CodeQuoteTerms
