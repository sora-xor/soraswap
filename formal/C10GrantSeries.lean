/- SPDX-License-Identifier: Apache-2.0 -/
import C10GrantRecord
import NativeC10History

/-! Preserve the actual native transaction associated with each receipt.
There is exactly one successful nonempty invocation per receipt. Neither
the local ledger nor the native store can restart in the middle. -/
namespace GrantSeries
open SoraSwap
open GrantRecord (Env Tx Result Issued column)
open NativeProgram (Store)
open MultiSigner (Step ledger invocations Call)
open SignerTimeline (Population)
open Ledger (State)
open EffectAudit (batches)
open SignerAudit (inputs)
open QuantityChain (advance)
open NativeC10Single (count)
open NativeC10History (Span)

variable {n : Nat}

inductive Tracked (env : Env n) :
    (p : Population) → State n → Store → Store → List (Step p n) → List (Tx n) → Prop
  | empty (p s w) : Tracked env p s w w [] []
  | next {tx : Tx n} {s v t : Store} {z : Result n} {tail more} :
      Issued env tx s v z →
      tx.run.d.network = env.network →
      Tracked env tx.run.p (ledger tx.run.s tx.run.xs) v t tail more →
      Tracked env tx.run.p tx.run.s s t (tx.run.xs ++ tail) (tx :: more)

variable {env : Env n} {tx : Tx n} {z : Result n} {w v t : Store}
  {p : Population} {s : State n} {steps : List (Step p n)} {jobs : List (Tx n)}
  {i : Nat} {x : Call n}

theorem fromSpan {lines bs packets}
    (receipts : Span compiled registryCodes bundle targetCalls signingBytes env.enc env.chain
      env.layout env.protect true env.network p s w t steps lines bs packets) :
    ∃ jobs, Tracked env p s w t steps jobs := by
  induction receipts with
  | nil => exact ⟨[],.empty _ _ _⟩
  | @cons ctx hist states inv limit d w v t run host view captures names lit cs rs log call a req
      tail rest bs ps recd net _ ih =>
    obtain ⟨more,tracked⟩ := ih
    let first : Tx n := ⟨ctx,hist,states,inv,limit,d,run,host,view,captures,names,lit⟩
    let result : Result n := ⟨cs,rs,log,call,a,req⟩
    exact ⟨first :: more,.next (env := env) (tx := first) (s := w) (v := v) (z := result) recd net tracked⟩

theorem history (runs : Tracked env p s w t steps jobs) :
    ∃ lines bs packets, Span compiled registryCodes bundle targetCalls signingBytes env.enc env.chain
      env.layout env.protect true env.network p s w t steps lines bs packets := by
  induction runs with
  | empty => exact ⟨[],[],[],.nil _ _ _⟩
  | next recd net _ ih =>
    obtain ⟨_,_,_,tail⟩ := ih
    exact ⟨_,_,_,.cons recd net tail⟩

theorem quiet (empty : invocations steps = []) (s : State n) : batches s (inputs steps) = [] := by
  induction steps with
  | nil => rfl
  | cons first steps ih =>
    cases first with
    | observe event =>
      cases event with
      | send _ msg => cases msg <;> exact ih empty
      | _ => exact ih empty
    | invoke _ => simp [invocations] at empty

theorem one (ok : Issued env tx w v z) :
    batches tx.run.s (inputs tx.run.xs) = [z.call] := by
  obtain ⟨front,rest,cut,_⟩ := ok.receipt.released
  have receipt := ok.receipt.browser
  have attempts : count tx.run.xs = 1 := by rw [count,receipt.one]; rfl
  obtain ⟨left,right,_⟩ := NativeC10Single.isolate attempts cut
  have ran := receipt.executed
  have active := receipt.nonempty
  rw [receipt.operations] at active
  rw [← (NativeC10Single.quiet left tx.run.s).2] at ran
  rw [QuantityChain.split cut ran active,quiet left,quiet right]
  rfl

theorem size (runs : Tracked env p s w t steps jobs) :
    (batches s (inputs steps)).length = jobs.length := by
  induction runs with
  | empty => rfl
  | next recd _ _ ih =>
    rw [EffectAudit.append,one recd,List.singleton_append,List.length_cons,ih,List.length_cons]

theorem position (runs : Tracked env p s w t steps jobs)
    (hit : (batches s (inputs steps))[i]? = some x) :
    ∃ tx a b z, jobs[i]? = some tx ∧ Issued env tx a b z ∧ z.call = x ∧
      tx.run.p = p ∧ tx.run.d.network = env.network ∧
      tx.run.s = advance s ((batches s (inputs steps)).take i) := by
  induction runs generalizing i with
  | empty => simp [inputs,batches] at hit
  | @next tx w v t z tail rest recd net later ih =>
    rw [EffectAudit.append,one recd,List.singleton_append] at hit ⊢
    cases i with
    | zero => exact ⟨tx,w,v,z,rfl,recd,Option.some.inj hit,rfl,net,rfl⟩
    | succ i =>
      obtain ⟨job,a,b,result,idx,checked,call,pop,network,start⟩ := ih hit
      refine ⟨job,a,b,result,idx,checked,call,pop,network,?_⟩
      rw [List.take_succ_cons,advance,Ledger.commit,recd.receipt.browser.executed]
      exact start

end GrantSeries

open Lean in
run_elab do
  for name in #[
      `GrantSeries.fromSpan,
      `GrantSeries.history,
      `GrantSeries.quiet,
      `GrantSeries.one,
      `GrantSeries.size,
      `GrantSeries.position] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
