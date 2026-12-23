/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginRegistry
import SoraSwap.CodeMarginReserve

/-! A successful global action replays against its own filtered accounts.
The other markets share only the ledger effects. In particular, a foreign
existing row cannot be mistaken for an empty local key on a deposit. -/
namespace SoraSwap.CodeMarginProject
open CodeMarginBook (Book)
open CodeMarginRouting (Coherent Directory Request state attempt target)
open CodeMarginRegistry (save)
open CodeMarginHistory (execute permitted)
open MarginExecution (State Config)
open MarginExecution.Projection (prepare put move)

variable {n m k : Nat} {b : Book n m k} {r : Request n m k}
  {d : Directory} {c : Config n} {t : State n m}

theorem relevant (ok : Coherent b)
    (hit : execute c (state b (target b r)) (attempt d b r c) = some t)
    {call : MarginExecution.Call} (meth : r.method = .account call) :
    (b.localState (target b r)).account r.id = b.row r.id := by
  rcases CodeMarginRouting.bound hit meth ok with empty|link
  · simp [Book.localState,empty]
  · simp [Book.localState,link]

theorem localStep (ok : Coherent b)
    (hit : execute c (state b (target b r)) (attempt d b r c) = some t) :
    execute c (b.localState (target b r)) (attempt d b r c) =
      some ((save b r t).localState (target b r)) := by
  have grant := CodeMarginHistory.authorized hit
  cases meth : r.method with
  | penalty q =>
    obtain ⟨positive,paid⟩ := CodeMarginHistory.penalty (p := q) (by exact meth) hit
    obtain ⟨who,cap,rfl⟩ := MarginExecution.penalty_change paid
    simp only [permitted,attempt,meth] at grant
    simp only [attempt] at who
    simp [execute,permitted,attempt,meth,grant,positive,MarginExecution.Projection.setPenalty,
      who,cap,Book.localState,Book.rate,save]
  | account call =>
    have key := relevant ok hit meth
    obtain ⟨u,prep,ran,rows,rate⟩ := MarginExecution.unpack
      (CodeMarginHistory.acted (call := call) (by exact meth) hit)
    have allow : permitted (b.localState (target b r)) (attempt d b r c) = true := by
      cases call <;> simpa only [permitted,attempt,meth,key,state] using grant
    rw [execute,ite_eq_left allow]
    simp only [attempt,meth,MarginExecution.Projection.execute,key]
    simp only [state,attempt] at prep ran rows rate
    have eq : (save b r t).localState (target b r) =
        {b.localState (target b r) with
         ledger := t.ledger, account := put (b.localState (target b r)) r.id u.next} := by
      simp only [save,meth,Book.localState,Book.rate,rows,put]
      congr 1
      funext j
      by_cases h : j = r.id <;> simp [h,put]
    rw [eq]
    change (prepare c (b.rate (target b r)) r.actor (b.row r.id) call).bind _ = _
    rw [prep,Option.bind_some]
    simp only [Book.localState,ran,Option.map_some]

theorem foreign (ok : Coherent b)
    (hit : execute c (state b (target b r)) (attempt d b r c) = some t)
    {j : Fin k} (diff : j ≠ target b r) :
    (save b r t).localState j = {b.localState j with ledger := t.ledger} := by
  cases meth : r.method with
  | penalty q =>
    obtain ⟨_,_,rfl⟩ := MarginExecution.penalty_change
      (CodeMarginHistory.penalty (p := q) (by exact meth) hit).2
    simp [save,meth,Book.localState,Book.rate,state,diff]
  | account call =>
    obtain ⟨u,_,_,rows,_⟩ := MarginExecution.unpack
      (CodeMarginHistory.acted (call := call) (by exact meth) hit)
    have same := CodeMarginRouting.bound hit meth ok
    simp only [state,attempt] at rows
    simp only [save,meth,Book.localState,Book.rate,rows,put]
    congr 1
    funext i
    by_cases h : i = r.id
    · rcases same with empty|link <;> simp [Ne.symm diff, *]
    · simp [h]

end SoraSwap.CodeMarginProject
