/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmCommit
import SoraSwap.FarmRefinement

/-! Commit and replay of compiled calls. Reserve coverage is an explicit
prefix condition. Wallet and supply reconciliation require no reserve bound. -/
namespace SoraSwap.CodeFarmHistory
open CodeFarmRuntime
open CodeFarmClaim (Host Accurate)
open CodeFarmCommit (exactCall)
open CodePolicy (Loaded)
open FarmCustody (Venue)
open FarmCalls (Request Snapshot Traced)
open AssetAccess (Entry approved origins)

variable {n : Nat} {x : Loaded} {g : Host} {v : Venue n} {s t : Snapshot n} {r : Request n}
  {i : Ledger.State n}

theorem attempt (h : CodeFarmImage.Checked x) (a : Accurate g v) (past : Traced v i s) (r : Request n) :
    report x.file g v s r = (FarmCalls.attempt v s r).map fun t => (t,FarmRefinement.value v s r) := by
  rw [report,exactCall h a,Option.bind_some,FarmRefinement.call past]

theorem rollback {file : CodeImage.File} (fail : report file g v s r = none) (rs : List (Request n)) :
    commit file g v s r = s ∧ run file g v s (r :: rs) = run file g v s rs := by
  simp [run,commit,fail]

theorem rejected {why : FarmProgram.Failure} (h : CodeFarmImage.Checked x) (a : Accurate g v)
    (failed : FarmProgram.invoke v s r = .failed why) (rs : List (Request n)) :
    commit x.file g v s r = s ∧ run x.file g v s (r :: rs) = run x.file g v s rs := by
  apply rollback
  rw [report,exactCall h a,failed]
  rfl

theorem committed (h : CodeFarmImage.Checked x) (a : Accurate g v) (s : Snapshot n) (r : Request n) :
    commit x.file g v s r = FarmProgram.commit v s r := by
  rw [commit,report,exactCall h a,FarmProgram.commit]
  cases FarmProgram.invoke v s r <;> rfl

theorem replay (h : CodeFarmImage.Checked x) (a : Accurate g v)
    (s : Snapshot n) (rs : List (Request n)) :
    run x.file g v s rs = FarmProgram.run v s rs := by
  rw [run,FarmProgram.run,show commit x.file g v = FarmProgram.commit v from
    funext fun b => funext (committed h a b)]

theorem history (h : CodeFarmImage.Checked x) (a : Accurate g v) (past : Traced v i s)
    (rs : List (Request n)) :
    let z := run x.file g v s rs
    Traced v i z ∧ FarmCalls.Change s.positions z.positions := by
  rw [replay h a,FarmRefinement.replay past]
  exact FarmCalls.history past rs

theorem nonOwner (h : CodeFarmImage.Checked x) (a : Accurate g v) (past : Traced v i s)
    {key : String} {actor caller : Fin n} {j : Nat}
    (bound : FarmCalls.address s.positions key = some (actor,j)) (other : actor ≠ caller)
    (height q : Nat) (auth : Ledger.Admit n) :
    report x.file g v s ⟨height,caller,auth,.stake key q⟩ = none ∧
    report x.file g v s ⟨height,caller,auth,.unstake key q⟩ = none ∧
    report x.file g v s ⟨height,caller,auth,.claim key⟩ = none := by
  obtain ⟨stake,unstake,claim⟩ := FarmCalls.nonOwner bound other v height q auth
  simp [attempt h a past,stake,unstake,claim]

theorem reserve (h : CodeFarmImage.Checked x) (a : Accurate g v) (i : Ledger.State n)
    (height : Nat) (rs : List (Request n)) :
    0 ≤ FarmMonitor.audit v i height rs ↔
      ∀ k, FarmPrecision.Covered v i (run x.file g v (FarmCalls.initial i height) (rs.take k)) := by
  simp only [replay h a,FarmRefinement.reserve]

theorem reconcile (h : CodeFarmImage.Checked x) {entries : List Entry}
    (pass : approved entries) (roots : FarmJournal.Roots (origins entries .transfer)) :
    ∃ labels, FarmJournal.Bound entries labels ∧
      ∀ {n : Nat} {g : Host} {v : Venue n}, Accurate g v → ∀ (i : Ledger.State n) height rs,
        FarmCalls.Result entries labels v i (run x.file g v (FarmCalls.initial i height) rs) := by
  obtain ⟨labels,bound,all⟩ := FarmCalls.checked pass roots
  refine ⟨labels,bound,?_⟩
  intro n g v a i height rs
  have past : Traced v i (FarmCalls.initial i height) := ⟨_,.start height⟩
  rw [replay h a,FarmRefinement.replay past]
  exact all v i height rs

end SoraSwap.CodeFarmHistory
