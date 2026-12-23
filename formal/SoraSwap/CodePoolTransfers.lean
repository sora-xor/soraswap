/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePoolPublic

/-!
The transfer helper rejects a positive self-transfer and skips zero.
The common swap path applies the plan's list handle first, pays the
vault the actual debit and returns its other asset to the recipient.
-/
namespace SoraSwap.CodePoolTransfers
open CodePoolTable (Verified)
open CodePoolEval (Action Receipt Planner helper execute test settle inner planner prepend result)
open CodeQuoteEval (eval equal_test lt_test put Inputs)
open CodeImage (File)

variable {f : File} {e : Inputs} {p : Planner} {a b coin q : Nat}

def send (src dst asset amount : Nat) :=
  if 0 < amount then
    if dst = src then none else some [Action.transfer 4310 src dst asset amount]
  else some []

theorem moves (ok : Verified f) (e : Inputs) (src dst asset amount : Nat) :
    helper f e [src,dst,asset,amount] =
      (send src dst asset amount).map (fun actions => (⟨[0],actions⟩ : Receipt)) := by
  rw [helper,ok.helper,Option.bind_some]
  simp [CodePoolTable.transfer,execute,test,eval,lt_test,equal_test,send,prepend]
  split <;> try rfl
  split <;> rfl

theorem caller (ok : Verified f) (e : Inputs) (pos : 0 < q) :
    helper f e [a,a,coin,q] = none := by
  rw [moves ok]
  simp [send,pos]

def legs (e : Inputs) (src dst : Nat) (base : Bool) (words : Nat × Nat × Nat) :
    Option Receipt := do
  let input := e.field (if base then 58 else 60)
  let output := e.field (if base then 60 else 58)
  let deposit ← send src (e.field 15) input words.1
  let withdraw ← send (e.field 15) dst output words.2.1
  return ⟨[words.2.1],.fills words.2.2 :: (deposit ++ withdraw)⟩

def args (src dst amount minimum : Nat) (full base : Bool) :=
  [src,dst,amount,minimum,if full then 1 else 0,if base then 1 else 0]

theorem routed (ok : Verified f) (e : Inputs) (p : Planner) (src dst amount minimum : Nat)
    (full base : Bool) :
    settle f e p (args src dst amount minimum full base) =
      (p amount minimum full base).bind (legs e src dst base) := by
  rw [settle,ok.internal,Option.bind_some]
  cases base <;> cases full <;>
    simp [args,CodePoolTable.settle,CodePoolTable.selectOutput,execute,test,eval,equal_test,inner,planner]
  all_goals
    generalize p amount minimum _ _ = r
    cases r with
    | none => rfl
    | some w =>
      simp [CodePoolTable.pair,execute,eval,put,inner,result,guard,moves ok,legs,prepend]
      generalize send src (e.field 15) _ w.1 = deposit
      generalize send (e.field 15) dst _ w.2.1 = withdraw
      cases deposit <;> cases withdraw <;> simp

end SoraSwap.CodePoolTransfers
