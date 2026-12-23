/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Guarded
import SoraSwap.CodeC10SaleOrder

/-! Replay the last leg with the compiled sale helper. Observe the
two intermediate definition policies and keep the original admission
function for every leg. -/
namespace SoraSwap.CodeC10SaleHelper
open CodeC10Policy (Loaded)
open CodeC10Guarded (Bundle Answers dispatch observe payments exposed)
open CodeC10Sale (Issued remainder)
open SaleIssuance (Terms)
open SaleIssuance.Projection (issue)
open Ledger (State Admit Op step run)

variable {n : Nat} {files : List Loaded} {u : Terms n} {l t : State n} {auth : Admit n}

def payment (u : Terms n) : CodeC10Guarded.Call n :=
  ⟨.sale,u.factory,u.treasury,u.token,remainder u⟩

def first (u : Terms n) : Op n := ⟨u.token,.registerOnce⟩
def second (u : Terms n) : Op n := ⟨u.token,.mint u.factory u.supply⟩

def replay (files : List Loaded) (u : Terms n) (host : CodeEpochMachine.Host)
    (auth : Admit n) (l : State n) := do
  let defined ← step auth l (first u)
  let minted ← step auth defined (second u)
  let tail ← dispatch files (payment u) host
  run auth minted tail

theorem exact (images : Bundle files) (distinct : u.treasury ≠ u.factory)
    {host : CodeEpochMachine.Host} (answers : Answers (payment u) host) :
    replay files u host auth l = run auth l (issue u) := by
  simp only [replay,CodeC10Guarded.dispatched images answers]
  simp only [payment,Ne.symm distinct,ite_false,
    CodeC10Guarded.Call.payment,issue,remainder,List.cons_append,List.nil_append,run,first,second,
    Option.bind_eq_bind]
  by_cases pos : 0 < u.supply - u.claims - u.seed <;> simp [pos,gt_iff_lt]

structure Settles (files : List Loaded) (u : Terms n) (auth : Admit n) (l t : State n) : Prop where
  states : ∃ a b, step auth l (first u) = some a ∧ a.policy u.token = .once ∧
    step auth a (second u) = some b ∧ b.policy u.token = .closed ∧
    auth l (first u) = true ∧ auth a (second u) = true ∧
    (if remainder u > 0 then auth b (payment u).payment = true ∧
      step auth b (payment u).payment = some t else b = t)
  result : ∀ host, Answers (payment u) host →
    replay files u host auth l = some t ∧
    ∃ r, observe files (payment u) host = some r ∧ r.final = .returned [.raw 0] ∧
      payments r = (if remainder u > 0 then [CodeC10Guarded.packet .sale] else []) ∧
      exposed r = (if remainder u > 0 then [.src,.dst,.src,.dst,.asset,.qty,.raw 0] else [])

theorem settles (images : Bundle files) (sale : Issued u l t)
    (ok : run auth l (issue u) = some t) : Settles files u auth l t := by
  have diff := Ne.symm sale.valid.2.2
  constructor
  · simp only [issue,List.cons_append,List.nil_append,run] at ok
    obtain ⟨a,reg,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b,mint,tail⟩ := Option.bind_eq_some_iff.mp rest
    have once := Ledger.registered reg
    refine ⟨a,b,reg,once,mint,Ledger.once_consumed once mint,(Ledger.exact_step reg).1,
      (Ledger.exact_step mint).1,?_⟩
    unfold remainder
    split at tail
    · rename_i yes
      simp only [run,Option.bind_eq_some_iff,Option.some.injEq] at tail
      obtain ⟨_,send,rfl⟩ := tail
      rw [ite_eq_left yes]
      exact ⟨(Ledger.exact_step send).1,send⟩
    · rename_i no
      rw [ite_eq_right no]
      exact Option.some.inj tail
  · intro host answers
    have seen := CodeC10Guarded.observed images answers
    obtain ⟨log,events,stop⟩ := CodeC10Guarded.publication images answers seen
    refine ⟨(exact images sale.valid.2.2 answers).trans ok,_,seen,?_⟩
    simp only [payment,ne_eq,diff,not_false_eq_true,and_true,and_false,ite_false] at log events stop
    exact ⟨stop,events,log⟩

theorem rejected (images : Bundle files) (distinct : u.treasury ≠ u.factory)
    {host : CodeEpochMachine.Host} (answers : Answers (payment u) host)
    (failed : replay files u host auth l = none) :
    Ledger.commit auth l (issue u) = l := by
  rw [exact images distinct answers] at failed
  simp [Ledger.commit,failed]

end SoraSwap.CodeC10SaleHelper
