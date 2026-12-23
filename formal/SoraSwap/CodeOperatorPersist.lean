/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorWrites

/-! Persistent state after arbitrary prefixes. Compare a fold over the
image's actual writes with the next book and its full health scores.
Only the delay setting is in scope on a setDelay call. -/
namespace SoraSwap.CodeOperatorPersist
open CodeOperatorSelect (Registry input)
open CodeOperatorCommit (execute commit proposal save applied posted reading)
open CodeOperatorHistory (Attempt)
open CodeOperatorStorage (Canonical snapshot Store store after)
open CodeOperatorHealth (record Accurate run)
open CodeOperatorDefinitions (available effective)
open CodeOperatorRuntime (inspect)
open OperatorExecution (State Context Call Service Result)
open OperatorExecution.Projection (put initial prepare delaySlots)
open CodePolicy (Loaded)

variable {n m : Nat} {x : Loaded} {assets : Registry} {s : State n m}
  {a : Attempt n m} {out : Result n m} {h : Fin m → Nat}

structure Valid (s : State n m) : Prop where
  positive : 0 < delaySlots s.delay
  paired : ∀ i r, s.book i = some r → Canonical r

def index : Call n m → Option (Fin m)
  | .setDelay _ => none
  | .register i _ | .act i _ => some i

def focus (s : State n m) (h : Fin m → Nat) (call : Call n m) : Store n :=
  snapshot s.delay ((index call).map h |>.getD 0) ((index call).bind s.book)

def persist (file : CodeImage.File) (assets : Registry) (s : State n m) (h : Fin m → Nat)
    (a : Attempt n m) : Option (Store n) :=
  if (execute file assets a.ctx s a.call).isSome then do
    let f := input assets a.ctx s a.call
    let r ← inspect file f
    store f ((index a.call).map h |>.getD 0) (CodeOperatorDecode.writes r.log)
  else some (focus s h a.call)

theorem rows (valid : Valid s) (ctx : Context n) (call : Call n m) :
    ∀ r, (input assets ctx s call).row = some r → Canonical r := by
  cases call with
  | setDelay => intro _ h; cases h
  | register i _ => exact valid.paired i
  | act i task => cases task <;> exact valid.paired i

theorem insert (valid : Valid s) (l : Ledger.State n) (i : Fin m) {r : Service n}
    (pair : Canonical r) : Valid {s with ledger := l,book := put s i r} := by
  refine ⟨valid.positive,?_⟩
  intro j t seen
  by_cases same : j = i
  · simp [put,same] at seen
    exact seen ▸ pair
  · simp [put,same] at seen
    exact valid.paired j t seen

theorem next {tick : Ledger.Asset → Nat} {ctx : Context n} {call : Call n m}
    (valid : Valid s) (hit : OperatorExecution.Projection.execute tick ctx s call = some out) :
    Valid out.state ∧ ∀ z, reading call = some z → 0 ≤ z := by
  cases call with
  | register i t =>
    obtain ⟨_,_,_,rfl⟩ := OperatorExecution.registered hit
    refine ⟨insert valid _ i (by simp [Canonical,Staking.Operator.initial]),?_⟩
    intro z eq
    cases eq
    decide +kernel
  | setDelay slots =>
    obtain ⟨_,pos,_,rfl⟩ := OperatorExecution.delay_change hit
    exact ⟨⟨pos,valid.paired⟩,fun _ h => by cases h⟩
  | act i task =>
    obtain ⟨row,p,l,seen,plan,_,rfl⟩ := OperatorExecution.acted hit
    have old := valid.paired i row seen
    have pos := valid.positive
    constructor
    · apply insert valid
      cases task <;> simp only [prepare] at plan <;> split at plan <;> try contradiction
      all_goals cases plan
      all_goals first | exact old | (simp [Canonical] <;> omega)
    · intro z eq
      cases task <;> cases eq
      rw [prepare] at plan
      split at plan
      · rename_i g; exact g.2.2.2.2.1
      · contradiction

theorem score (h : Nat) (z : Option Int) (nonneg : ∀ x, z = some x → 0 ≤ x) :
    z.getD (h : Int) = ↑((z.map Int.toNat).getD h) := by
  cases z with
  | none => rfl
  | some v => exact (Int.toNat_of_nonneg (nonneg v rfl)).symm

theorem frame (ctx : Context n) (call : Call n m) :
    (input assets ctx s call).delay = s.delay := by
  cases call with
  | act i task => cases task <;> rfl
  | _ => rfl

theorem saved {ctx : Context n} {call : Call n m} {p : CodeOperatorExecution.Proposal n}
    (h : Fin m → Nat) (ok : save s call p out.state.ledger = some out)
    (positive : ∀ z, p.health = some z → 0 ≤ z) :
    after (input assets ctx s call) ((index call).map h |>.getD 0) p.change p.health =
      focus out.state (record h call p.health) call := by
  generalize out.state.ledger = l at ok
  cases call <;> cases e : p.change <;> simp only [save,e] at ok <;> cases ok
  all_goals
    simp only [after,frame,focus,index,record,Option.map_some,Option.bind_some,
      Option.getD_some,CodeOperatorHealth.update,put,ite_true,score _ _ positive]
  all_goals rfl

theorem step (ok : CodeOperatorImage.Checked x) (valid : Valid s) (accurate : Accurate s h)
    (assets : Registry) (a : Attempt n m) :
    let y := run x.file assets s h [a]
    Valid y.1 ∧ Accurate y.1 y.2 ∧ persist x.file assets s h a = some (focus y.1 y.2 a.call) := by
  rw [run,persist]
  cases hit : execute x.file assets a.ctx s a.call with
  | none => exact ⟨valid,accurate,rfl⟩
  | some out =>
    have agree := available (a := a) ok hit
    obtain ⟨_,p,seen,prop,_,_,measurement,_,store⟩ := applied ok agree hit
    have ran := (posted ok agree).symm.trans hit
    obtain ⟨nextState,positive⟩ := next valid ran
    obtain ⟨r,log,written⟩ := CodeOperatorWrites.snapshotExact ok
      (((index a.call).map h).getD 0) (rows valid _ _) seen
    have update := saved (assets := assets) (ctx := a.ctx) h store (by rw [measurement]; exact positive)
    rw [measurement] at update
    simp only [prop,Option.bind_eq_bind,Option.bind_some,run,Option.isSome_some,
      ite_true,log,written,update,measurement]
    exact ⟨nextState,CodeOperatorHealth.accurate accurate ran,trivial⟩

theorem chain (file : CodeImage.File) (assets : Registry)
    (s : State n m) (h : Fin m → Nat) (a : Attempt n m) (xs : List (Attempt n m)) :
    let first := run file assets s h [a]
    run file assets s h (a :: xs) = run file assets first.1 first.2 xs := by
  simp only [run]
  cases execute file assets a.ctx s a.call <;> rfl

theorem stable (ok : CodeOperatorImage.Checked x) (valid : Valid s) (accurate : Accurate s h)
    (assets : Registry) (xs : List (Attempt n m)) :
    let y := run x.file assets s h xs
    Valid y.1 ∧ Accurate y.1 y.2 ∧ y.1 = (CodeOperatorBatch.run x.file assets s xs).1 := by
  induction xs generalizing s h with
  | nil => exact ⟨valid,accurate,rfl⟩
  | cons a xs ih =>
    obtain ⟨pair,health,_⟩ := step ok valid accurate assets a
    rw [chain,CodeOperatorBatch.run]
    obtain ⟨paired,scores,eq⟩ := ih pair health
    refine ⟨paired,scores,?_⟩
    rw [eq,run]
    cases execute x.file assets a.ctx s a.call <;> rfl

theorem persisted (ok : CodeOperatorImage.Checked x) (l : Ledger.State n) (assets : Registry)
    (xs : List (Attempt n m)) (a : Attempt n m) :
    let before := run x.file assets (initial l) (fun _ => 0) xs
    let last := run x.file assets before.1 before.2 [a]
    persist x.file assets before.1 before.2 a = some (focus last.1 last.2 a.call) ∧
      Valid last.1 ∧ Accurate last.1 last.2 ∧
      before.1 = (CodeOperatorBatch.run x.file assets (initial l) xs).1 := by
  have start : Valid (initial l : State n m) := ⟨by exact (show 0 < 7200 by decide),fun _ _ h => by cases h⟩
  have init : Accurate (initial l : State n m) (fun _ => 0) := fun _ _ h => by cases h
  obtain ⟨pair,health,same⟩ := stable ok start init assets xs
  obtain ⟨paired,scores,eq⟩ := step ok pair health assets a
  exact ⟨eq,paired,scores,same⟩

end SoraSwap.CodeOperatorPersist
