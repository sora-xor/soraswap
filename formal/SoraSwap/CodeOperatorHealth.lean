/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorBatch
import SoraSwap.CodeOperatorRead

/-! Keep the full score stored by registration and heartbeat alongside
the accounting projection. A failed attempt cannot replace that score. -/
namespace SoraSwap.CodeOperatorHealth
open OperatorExecution (State Service Context Call Task Result Plan)
open OperatorExecution.Projection (prepare put perform silent initial)
open CodeOperatorCommit (execute proposal applied posted compatible Complete reading)
open CodeOperatorSelect (Registry)
open CodeOperatorHistory (Attempt)
open CodeOperatorRead (View ask visible)
open CodePolicy (Loaded)

variable {n m : Nat}

def represents (r : Service n) (h : Nat) :=
  h ≤ 10000 * 10^28 ∧ r.funds.healthy = decide (h ≥ 5000 * 10^28)

def Accurate (s : State n m) (h : Fin m → Nat) :=
  ∀ i r, s.book i = some r → represents r (h i)

def update (h : Fin m → Nat) (i : Fin m) (score : Option Int) :=
  fun j => if j = i then (score.map Int.toNat).getD (h j) else h j

def record (h : Fin m → Nat) (call : Call n m) (score : Option Int) :=
  match call with
  | .register i _ | .act i _ => update h i score
  | .setDelay _ => h

variable {x : Loaded} {assets : Registry} {tick : Ledger.Asset → Nat}
  {s : State n m} {h : Fin m → Nat} {r : Service n} {ctx : Context n}
  {call : Call n m} {out : Result n m}

theorem replaced (start : Accurate s h) (l : Ledger.State n) (i : Fin m) (score : Option Int)
    (new : represents r ((score.map Int.toNat).getD (h i))) :
    Accurate { s with ledger := l,book := put s i r } (update h i score) := by
  intro j y seen
  by_cases same : j = i
  · subst j
    simp [put] at seen
    subst y
    simpa [update] using new
  · simp [put,same] at seen
    simpa [update,same] using start j y seen

theorem measured {a : Nat} {d : Option Nat} {task : Task} {p : Plan n}
    (start : represents r a) (hit : prepare tick d ctx r task = some p) :
    represents p.next ((CodeOperatorPlan.measurement task).map Int.toNat |>.getD a) := by
  cases task <;> simp only [prepare] at hit <;> split at hit <;> try contradiction
  all_goals cases hit
  all_goals first | exact start | skip
  simp only [represents,CodeOperatorPlan.measurement,Option.map_some,Option.getD_some]
  constructor
  · omega
  · apply decide_eq_decide.mpr
    omega

theorem initialRating (t : OperatorExecution.Terms n) :
    represents ⟨t,Staking.Operator.initial,0⟩ CodeOperatorExecution.maximum.toNat := by
  have eq : CodeOperatorExecution.maximum.toNat = 10000 * 10^28 := by decide +kernel
  rw [eq]
  exact ⟨Nat.le_refl _,show true = decide ((10000 : Nat) * 10^28 ≥ 5000 * 10^28) from
    (decide_eq_true (by omega)).symm⟩

theorem accurate (start : Accurate s h)
    (hit : OperatorExecution.Projection.execute tick ctx s call = some out) :
    Accurate out.state (record h call (reading call)) := by
  cases call with
  | register i t =>
    have done := (OperatorExecution.authorized hit).2
    rw [perform] at done
    split at done <;> cases done
    rw [record,reading]
    apply replaced start
    rw [Option.map_some,Option.getD_some]
    exact initialRating t
  | setDelay slots =>
    have done := (OperatorExecution.authorized hit).2
    rw [perform] at done
    split at done <;> cases done
    exact start
  | act i task =>
    obtain ⟨row,p,l,seen,plan,_,rfl⟩ := OperatorExecution.acted hit
    rw [record,reading]
    apply replaced start
    exact measured (start i row seen) plan

def run (file : CodeImage.File) (assets : Registry) :
    State n m → (Fin m → Nat) → List (Attempt n m) → State n m × (Fin m → Nat)
  | s,h,[] => (s,h)
  | s,h,a :: xs =>
    match execute file assets a.ctx s a.call with
    | none => run file assets s h xs
    | some t =>
      let score := (proposal file assets a.ctx s a.call).bind (·.health)
      run file assets t.state (record h a.call score) xs

def latest (h : Fin m → Nat) : List (Attempt n m) → List Bool → Fin m → Nat
  | a :: xs,true :: bits => latest (record h a.call (reading a.call)) xs bits
  | _ :: xs,false :: bits => latest h xs bits
  | _,_ => h

theorem exactRun (ok : CodeOperatorImage.Checked x) (all : Complete assets tick)
    (start : Accurate s h) (xs : List (Attempt n m)) :
    let y := run x.file assets s h xs
    let z := CodeOperatorBatch.run x.file assets s xs
    y.1 = z.1 ∧ y.2 = latest h xs z.2.1 ∧ Accurate y.1 y.2 := by
  induction xs generalizing s h with
  | nil => exact ⟨rfl,rfl,start⟩
  | cons a xs ih =>
    rw [run,CodeOperatorBatch.run]
    cases hit : execute x.file assets a.ctx s a.call with
    | none => exact ih start
    | some t =>
      obtain ⟨_,p,_,seen,_,_,score,_⟩ := applied ok (compatible all) hit
      rw [posted ok (compatible all)] at hit
      simp only [seen,Option.bind_some,score]
      exact ih (accurate start hit)

theorem observed (ok : CodeOperatorImage.Checked x) (all : Complete assets tick)
    (l : Ledger.State n) (xs : List (Attempt n m)) (ctx : Context n) (v : View m) :
    let y := run x.file assets (initial l) (fun _ => 0) xs
    let z := CodeOperatorBatch.run x.file assets (initial l) xs
    Accurate y.1 y.2 ∧ ask x.file ctx y.1 y.2 v =
      some (visible z.1 (latest (fun _ => 0) xs z.2.1) v) := by
  have start : Accurate (initial l : State n m) (fun _ => 0) := fun _ _ h => by cases h
  obtain ⟨state,score,last⟩ := exactRun ok all start xs
  refine ⟨last,?_⟩
  rw [CodeOperatorRead.exactView ok,state,score]

end SoraSwap.CodeOperatorHealth
