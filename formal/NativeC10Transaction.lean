/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Audit

/-!
Commit the linked Iroha program in one transaction. A missing translation
is separate from an error returned by a handler. The trace contains
committed handler events, including auxiliary events. Charges assessed
by a separate rejected-transaction path lie outside this transaction.
-/
namespace SoraSwap.NativeC10Transaction
open NativeC10Routing (Domains dispatch actor)
open NativeC10Handlers (calls Handled)
open NativeProgram (Call Store perform run writes commit)
open NativeScale (Layout)
open CodeC10HostQueue (Effect)
open NativeDirect (Row segments)
open NativeEffects (trace)

variable {n : Nat}
def posted (w : Store) : List Call → List Iroha.LedgerEvent
  | [] => []
  | c :: cs =>
    match perform w c with
    | .error _ => []
    | .ok u => writes w c ++ posted u cs

structure Record where
  error : Option Iroha.Err
  events : List Iroha.LedgerEvent

def settle (m : Layout n) (d : Domains) (w : Store) (es : List (Effect n)) :
    Option (Store × Record) := do
  let cs ← calls m d es
  let (receipt,last) := commit w cs
  return (last,⟨receipt.error,posted w receipt.committed⟩)

variable {m : Layout n} {d : Domains} {w v : Store} {es : List (Effect n)}
  {cs : List Call} {rs : List Row} {err : Iroha.Err}

theorem recorded (h : Handled m d w es cs rs v) :
    posted w cs = trace (segments rs) := by
  induction h with
  | done => rfl
  | cons _ _ first _ ih =>
    simp only [posted,first.ok,first.actual,ih]
    rfl

theorem settled (h : Handled m d w es cs rs v) :
    settle m d w es = some (v,⟨none,trace (segments rs)⟩) := by
  simp only [settle,h.exact.1,Option.bind_eq_bind,Option.bind_some,commit,h.executed.ok,recorded h]
  rfl

theorem translated {pre post : List Call} {c : Call}
    (hit : calls m d es = some (pre ++ c :: post)) :
    ∃ left e right, es = left ++ e :: right ∧ calls m d left = some pre ∧
      dispatch m d e = some c ∧ calls m d right = some post := by
  induction pre generalizing es with
  | nil =>
    cases es with
    | nil => cases hit
    | cons e rest =>
      simp [calls,List.mapM_cons,Option.bind_eq_some_iff] at hit
      exact ⟨[],e,rest,rfl,rfl,hit.1,hit.2⟩
  | cons a pre ih =>
    cases es with
    | nil => cases hit
    | cons e rest =>
      simp [calls,List.mapM_cons,Option.bind_eq_some_iff] at hit
      obtain ⟨left,b,right,rfl,first,here,last⟩ := ih hit.2
      refine ⟨e :: left,b,right,rfl,?_,here,last⟩
      unfold calls at first
      simp [calls,List.mapM_cons,hit.1,first]

theorem rejected (input : calls m d es = some cs) (fail : run w cs = .error err) :
    settle m d w es = some (w,⟨some err,[]⟩) ∧
    ∃ left e right pre bad post mid, es = left ++ e :: right ∧ cs = pre ++ bad :: post ∧
      calls m d left = some pre ∧ dispatch m d e = some bad ∧ bad.actor = actor e ∧
      run w pre = .ok mid ∧ perform mid bad = .error err ∧
      ∀ tail, commit w (pre ++ bad :: tail) = (⟨some err,[]⟩,w) := by
  obtain ⟨pre,bad,post,mid,rfl,first,here⟩ := NativeProgram.first_error fail
  obtain ⟨left,e,right,eq,front,hit,_⟩ := translated input
  have failed := NativeProgram.rollback first here
  exact ⟨by rw [settle,input]; simp [failed,posted],left,e,right,pre,bad,post,mid,eq,rfl,
    front,hit,(NativeC10Routing.properties hit).1,first,here,failed⟩

end SoraSwap.NativeC10Transaction
