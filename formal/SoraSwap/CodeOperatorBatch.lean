/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorCommit
import SoraSwap.CodeOperatorScale

/-! Keep the status of each attempt. Include a proposed payment only
after the corresponding state transition and ledger admission succeed. -/
namespace SoraSwap.CodeOperatorBatch
open CodeOperatorCommit (execute proposal posted applied compatible Complete)
open CodeOperatorSelect (Registry)
open CodeOperatorHistory (Attempt journal packets payments accepted due scheduled)
open OperatorExecution (State Context Result Sound Stable Solvent Right available
  forId paid increase collect)
open OperatorExecution.Projection (initial applyCall silent)
open CodeOperatorScale (Aligned Fits guarded)
open CodePolicy (Loaded)
open Ledger (Op Asset)

variable {n m : Nat}

def run (file : CodeImage.File) (assets : Registry) :
    State n m → List (Attempt n m) → State n m × List Bool × List (Op n)
  | s,[] => (s,[],[])
  | s,a :: xs =>
    let result := execute file assets a.ctx s a.call
    let next := run file assets (result.getD ⟨s,silent⟩).state xs
    let ops := if result.isSome then
        ((proposal file assets a.ctx s a.call).map fun q => payments q.flow).getD [] else []
    (next.1,result.isSome :: next.2.1,ops ++ next.2.2)

variable {x : Loaded} {assets : Registry} {tick sc : Asset → Nat} {s : State n m}

theorem exactRun (ok : CodeOperatorImage.Checked x) (all : Complete assets tick)
    (s : State n m) (xs : List (Attempt n m)) :
    run x.file assets s xs =
      ((CodeOperatorHistory.run tick s xs).1,(CodeOperatorHistory.run tick s xs).2,
        packets (journal tick s xs)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [run,CodeOperatorHistory.first,journal]
    have eq := posted (ctx := a.ctx) (s := s) (call := a.call) ok (compatible all)
    cases hit : OperatorExecution.Projection.execute tick a.ctx s a.call with
    | none =>
      simp only [eq,hit,applyCall,Option.getD_none,Option.isSome_none,ih]
      rfl
    | some t =>
      have success := eq.trans hit
      obtain ⟨_,p,_,seen,flow,_⟩ := applied ok (compatible all) success
      simp only [success,applyCall,hit,Option.getD_some,Option.isSome_some,ih,ite_true,seen,
        Option.map_some,flow,packets,List.flatMap_cons]

theorem accounting (ok : CodeOperatorImage.Checked x) (all : Complete assets tick)
    (safe : Sound tick s) (xs : List (Attempt n m)) :
    let y := run x.file assets s xs
    Sound tick y.1 ∧ Stable s y.1 ∧ y.1.ledger.supply = s.ledger.supply ∧
      y.2.1.length = xs.length ∧
      CodeOperatorHistory.replay s.ledger xs (journal tick s xs) = some y.1.ledger := by
  rw [exactRun ok all]
  have pos : ∀ a, 0 < tick a := by
    intro a
    obtain ⟨_,_,h⟩ := all a
    rw [h]; exact Nat.pow_pos (by decide)
  obtain ⟨a,b,d,_,f⟩ := CodeOperatorHistory.accounting pos safe xs
  exact ⟨a,b,d,f,CodeOperatorHistory.replayExact ..⟩

theorem wallet (ok : CodeOperatorImage.Checked x) (all : Complete assets tick)
    (s : State n m) (xs : List (Attempt n m)) (coin : Asset) (who : Fin n) :
    let y := run x.file assets s xs
    y.1.ledger.balance coin who + Accounting.sumFor coin (Ledger.debit who) y.2.2 =
      s.ledger.balance coin who + Accounting.sumFor coin (Ledger.credit who) y.2.2 := by
  rw [exactRun ok all]
  exact CodeOperatorHistory.wallet ..

theorem rights (ok : CodeOperatorImage.Checked x) (all : Complete assets tick)
    (s : State n m) (xs : List (Attempt n m)) (r : Right) (i : Fin m) :
    let rs := journal tick s xs
    available r (run x.file assets s xs).1 i + (rs.map (forId i (paid r))).sum =
      available r s i + (rs.map (forId i (increase r))).sum := by
  rw [exactRun ok all]
  exact CodeOperatorHistory.rights ..

theorem schedule (ok : CodeOperatorImage.Checked x) (all : Complete assets tick)
    (s : State n m) (xs : List (Attempt n m)) (i : Fin m) :
    let y := run x.file assets s xs
    due y.1 i = scheduled i (due s i) s.delay xs y.2.1 := by
  rw [exactRun ok all]
  exact CodeOperatorHistory.schedule ..

theorem noReplay (ok : CodeOperatorImage.Checked x) (all : Complete assets tick)
    (safe : Sound tick s) (ctx : Context n) (r : Right) (i : Fin m) {out : Result n m}
    (hit : execute x.file assets ctx s (.act i (collect r)) = some out)
    (xs : List (Attempt n m))
    (nothing : ((journal tick out.state xs).map (forId i (increase r))).sum = 0)
    (other : Context n) :
    execute x.file assets other (run x.file assets out.state xs).1 (.act i (collect r)) = none := by
  rw [posted ok (compatible all)] at hit
  rw [posted ok (compatible all),exactRun ok all]
  apply CodeOperatorHistory.noReplay _ safe ctx r hit xs nothing other
  intro a
  obtain ⟨_,_,h⟩ := all a
  rw [h]; exact Nat.pow_pos (by decide)

theorem fresh (ok : CodeOperatorImage.Checked x) (all : Complete assets (LedgerScale.tick sc))
    {l : Ledger.State n} (safe : LedgerScale.Safe sc l) (xs : List (Attempt n m)) :
    let y := run x.file assets (initial l) (guarded sc (initial l) xs)
    Solvent y.1 ∧ Sound (LedgerScale.tick sc) y.1 ∧ y.1.ledger.supply = l.supply ∧
      LedgerScale.Safe sc y.1.ledger ∧ Aligned sc y.1 ∧ Fits sc y.2.2 := by
  rw [exactRun ok all]
  exact CodeOperatorScale.started safe xs

theorem rejectedOmitted (ok : CodeOperatorImage.Checked x) (all : Complete assets tick)
    (s : State n m) (xs : List (Attempt n m)) :
    let y := run x.file assets s xs
    let keep := accepted xs y.2.1
    run x.file assets s keep = (y.1,List.replicate keep.length true,y.2.2) := by
  simp only [exactRun ok all]
  obtain ⟨eq,trace⟩ := CodeOperatorHistory.omitRejected tick s xs
  rw [eq,trace]

end SoraSwap.CodeOperatorBatch
