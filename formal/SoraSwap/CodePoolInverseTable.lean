/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePoolInverseMachine

/-!
The denominator for decimal one is one scale-28 unit in the arithmetic
model. The million in the exact ratio is a scale-zero decimal. Bind
these and the two typed integer constants to canonical pool literals.
-/
namespace SoraSwap.CodePoolInverse
open CodeImage (File)
open CodeQuoteIR (Expr)
open CodeC10Literals (numeric)

def numbers : List (Nat × NumericScalar.Scalar) := [
  (9,⟨.integer,1,0⟩),(41,⟨.integer,28,0⟩),
  (42,⟨.decimal,1_000_000,0⟩),(43,⟨.decimal,1,0⟩)]

def keep : Program :=
  .bind 3044 (.ratio (.sub (.num 1_000_000) (.arg 0)) (.num 1_000_000))
    (.done [.result 3044 0])

def adjusted : Program :=
  .bind 3005 (.call 3025 [.arg 1])
    (.bind 3014 (.rounded false (.arg 0) (.result 3005 0) (.num unit) (.num 28))
      (.done [.result 3014 0]))

def smaller : Program :=
  .choose (.arg 0) (.arg 1) (.done [.arg 0]) (.done [.arg 1])

def invert (base : Bool) (next : Expr → Program) : Program :=
  if base then .bind 7670 (.rounded true (.arg 1) (.num unit) (.arg 2) (.num 28))
    (next (.result 7670 0))
  else .bind 7877 (.rounded true (.arg 1) (.arg 2) (.num unit) (.num 28))
    (next (.result 7877 0))

def needed (base : Bool) := invert base fun net => .done [net]

def capped (base : Bool) := invert base fun net =>
  .bind 7678 (.call 3025 [.arg 4])
    (.bind 7686 (.rounded true net (.num unit) (.result 7678 0) (.arg 5))
      (.bind 7694 (.call 3731 [.arg 0,.result 7686 0])
        (.done [.result 7694 0,.arg 1])))

def forward (base : Bool) : Program :=
  let pc := if base then 7654 else 7867
  let num := if base then Expr.arg 2 else .num unit
  let den := if base then Expr.num unit else .arg 2
  .bind 7641 (.call 2991 [.arg 0,.arg 4])
    (.bind pc (.rounded false (.result 7641 0) num den (.arg 6))
      (.choose (.arg 1) (.result pc 0) (capped base) (.done [.arg 0,.result pc 0])))

def check (f : File) :=
  signatures f && numbers.all (fun x => decide (numeric f x.1 x.2)) &&
    decide (helper f multiplier = some keep ∧ helper f adjustment = some adjusted ∧
      helper f minimum = some smaller) &&
    [true,false].all fun base => decide
      (inverse f base = some (needed base) ∧ fragment f base = some (forward base))

structure Checked (f : File) : Prop where
  abi : signatures f = true
  literals : ∀ x ∈ numbers, numeric f x.1 x.2
  rate : helper f multiplier = some keep
  net : helper f adjustment = some adjusted
  least : helper f minimum = some smaller
  price : ∀ base, inverse f base = some (needed base)
  calculation : ∀ base, fragment f base = some (forward base)

theorem checked {f : File} (ok : check f = true) : Checked f := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨abi,nums⟩,rate,net,least⟩,casesOK⟩ := ok
  exact ⟨abi,nums,rate,net,least,fun b => (casesOK b (by cases b <;> decide)).1,
    fun b => (casesOK b (by cases b <;> decide)).2⟩

end SoraSwap.CodePoolInverse
