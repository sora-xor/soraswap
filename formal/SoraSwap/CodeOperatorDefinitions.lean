/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorBatch

/-!
Partial asset definitions. Only an unbond request reads the bond
asset definition. A missing definition aborts that request. A present
definition with an omitted scale allows all 28 decimal places.
-/
namespace SoraSwap.CodeOperatorDefinitions
open CodeOperatorSelect (Registry tick)
open CodeOperatorCommit (Compatible execute proposal)
open CodeOperatorHistory (Attempt journal packets payments)
open OperatorExecution (State Call Context Service Result Task Role)
open OperatorExecution.Projection (applyCall prepare role)
open CodePolicy (Loaded)
open Ledger (Asset)

variable {n m : Nat} {x : Loaded} {s : State n m} {a b : Attempt n m}
  {assets : Registry} {sc : Asset → Nat} {out : Result n m}

def effective (assets : Registry) (coin : Asset) := tick (assets coin).join

theorem positive (assets : Registry) (coin : Asset) : 0 < effective assets coin :=
  Nat.pow_pos (by decide)

def bond (s : State n m) : Call n m → Option Asset
  | .act i (.request _) => (s.book i).map (fun r => r.terms.bond)
  | _ => none

/-- Reproduce the missing-definition rejection using the existing role
gate of the accounting projection. No other role or call is changed. -/
def adjust (assets : Registry) (s : State n m) (a : Attempt n m) :=
  if (bond s a.call).any (fun coin => (assets coin).isNone) then
    {a with ctx := {a.ctx with granted := fun r => r != .assetOps && a.ctx.granted r}}
  else a

def adapt (assets : Registry) : State n m → List (Attempt n m) → List (Attempt n m)
  | _,[] => []
  | s,a :: xs =>
    let b := adjust assets s a
    b :: adapt assets (applyCall (effective assets) b.ctx s b.call).state xs

theorem available (ok : CodeOperatorImage.Checked x)
    (hit : execute x.file assets a.ctx s a.call = some out) :
    Compatible assets (effective assets) s a.call := by
  unfold Compatible
  split
  · rename_i i q h
    intro r seen
    cases found : assets r.terms.bond with
    | none =>
      rw [h,execute,CodeOperatorCommit.missing seen found ok] at hit
      contradiction
    | some d => exact ⟨d,rfl,by rw [effective,found]; rfl⟩
  · trivial

theorem posted (ok : CodeOperatorImage.Checked x) (assets : Registry)
    (s : State n m) (a : Attempt n m) :
    let b := adjust assets s a
    execute x.file assets a.ctx s a.call =
      OperatorExecution.Projection.execute (effective assets) b.ctx s b.call := by
  unfold adjust
  split
  · rename_i absent
    unfold bond at absent
    split at absent
    · rename_i i q h
      cases seen : s.book i with
      | none => simp [seen] at absent
      | some r =>
        have missing : assets r.terms.bond = none := by simpa [seen] using absent
        simp only [h,execute,CodeOperatorCommit.missing seen missing ok,Option.bind_none]
        simp [OperatorExecution.Projection.execute,role]
    · contradiction
  · rename_i present
    apply CodeOperatorCommit.posted ok
    unfold Compatible
    split
    · rename_i i q h
      intro r seen
      cases found : assets r.terms.bond with
      | none => simp [bond,h,seen,found] at present
      | some d => exact ⟨d,rfl,by rw [effective,found]; rfl⟩
    · trivial

/-- The grant, owner, positivity and balance checks precede the lookup.
No definition is needed to account for earlier rejections. -/
def queried (s : State n m) (a : Attempt n m) : Option Asset :=
  match a.call with
  | .act i (.request q) => do
    let r ← s.book i
    guard (a.ctx.granted .assetOps ∧ r.terms.owner = a.ctx.actor ∧ 0 < q ∧ q ≤ r.funds.bonded)
    return r.terms.bond
  | _ => none

def requested : CodeOperatorMachine.Path → List CodeOperatorMachine.Cell
  | .request .missing | .request (.bad _) | .request (.saved ..) => [CodeOperatorSpec.value 13]
  | _ => []

def lookups (log : List CodeOperatorMachine.Event) := log.filterMap fun e => match e with
  | .definition coin => some coin
  | _ => none

set_option maxRecDepth 32768 in
theorem accesses (p : CodeOperatorMachine.Path) :
    lookups (CodeOperatorSpec.spec p).log = requested p := by
  have all : CodeOperatorSpec.paths.all (fun path =>
      decide (lookups (CodeOperatorSpec.spec path).log = requested path)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all p (CodeOperatorSpec.exhaustive p))

def observed (file : CodeImage.File) (assets : Registry) (s : State n m) (a : Attempt n m) :=
  if a.ctx.granted (role a.call) then
    let f := CodeOperatorSelect.input assets a.ctx s a.call
    (CodeOperatorRuntime.inspect file f).map fun r =>
      (lookups r.log).filterMap fun coin =>
        if coin = CodeOperatorSpec.value 13 then f.row.map (fun row => row.terms.bond) else none
  else some []

/-- The agreement condition concerns exactly the definitions read by
the checked program after the host's role gate. -/
theorem exactQueries (ok : CodeOperatorImage.Checked x) (assets : Registry)
    (s : State n m) (a : Attempt n m) :
    observed x.file assets s a = some (queried s a).toList := by
  rcases a with ⟨ctx,call⟩
  simp only [observed,CodeOperatorRuntime.actual ok,Option.map_some,accesses]
  cases call with
  | register | setDelay =>
    simp [queried,CodeOperatorSelect.input,CodeOperatorSelect.base,CodeOperatorSelect.select,requested]
  | act i task =>
    cases task <;> simp [queried,CodeOperatorSelect.input,CodeOperatorSelect.active,
      CodeOperatorSelect.base,CodeOperatorSelect.select,requested]
    rename_i q
    cases seen : s.book i with
    | none => simp [CodeOperatorSelect.request]
    | some r =>
      by_cases grant : ctx.granted .assetOps = true
      case neg => simp [role,grant,guard]
      by_cases owner : r.terms.owner = ctx.actor
      case neg => simp [role,grant,owner,guard,CodeOperatorSelect.request]
      by_cases zero : q = 0
      case pos => simp [role,grant,owner,zero,guard,CodeOperatorSelect.request]
      have pos := Nat.pos_of_ne_zero zero
      by_cases room : q ≤ r.funds.bonded
      case neg => simp [role,grant,owner,zero,room,guard,CodeOperatorSelect.request,← Nat.not_le]
      simp [role,grant,owner,zero,pos,room,guard,CodeOperatorSelect.request,← Nat.not_le]
      cases CodeOperatorSelect.definition assets (some r) with
      | none => rfl
      | some d =>
        by_cases precise : q / tick d * tick d = q <;> simp [precise]

def Agrees (assets : Registry) (sc : Asset → Nat) (s : State n m) (a : Attempt n m) :=
  ∀ coin, queried s a = some coin → ∃ d, assets coin = some d ∧ sc coin = tick d

theorem localPost (ok : CodeOperatorImage.Checked x) (same : Agrees assets sc s a) :
    execute x.file assets a.ctx s a.call = OperatorExecution.Projection.execute sc a.ctx s a.call := by
  by_cases agree : Compatible assets sc s a.call
  · exact CodeOperatorCommit.posted ok agree
  rw [posted ok]
  unfold Compatible at agree
  split at agree
  · rename_i i q h
    cases seen : s.book i with
    | none => exact False.elim (agree (by simp [seen]))
    | some r =>
      have early : ¬(a.ctx.granted .assetOps ∧ r.terms.owner = a.ctx.actor ∧
          0 < q ∧ q ≤ r.funds.bonded) := by
        intro valid
        apply agree
        intro t found
        rw [seen] at found
        cases found
        exact same _ (by simp [queried,h,seen,guard,valid])
      have blocked (tick : Asset → Nat) :
          OperatorExecution.Projection.execute tick a.ctx s a.call = none := by
        rw [h]
        cases hit : OperatorExecution.Projection.execute tick a.ctx s (.act i (.request q)) with
        | none => rfl
        | some u =>
          obtain ⟨t,p,l,found,plan,_⟩ := OperatorExecution.acted hit
          rw [seen] at found
          cases found
          simp only [prepare] at plan
          split at plan
          · rename_i ready
            exact False.elim (early ⟨(OperatorExecution.authorized hit).1,ready.1,ready.2.1,ready.2.2.1⟩)
          · contradiction
      rw [blocked sc]
      unfold adjust
      split
      · simp [h,OperatorExecution.Projection.execute,role]
      · exact blocked _
  · contradiction

def Matches (assets : Registry) (sc : Asset → Nat) :
    State n m → List (Attempt n m) → Prop
  | _,[] => True
  | s,a :: xs =>
    Agrees assets sc s a ∧ Matches assets sc (applyCall sc a.ctx s a.call).state xs

theorem chain (ok : CodeOperatorImage.Checked x)
    (eq : execute x.file assets a.ctx s a.call =
      OperatorExecution.Projection.execute sc b.ctx s b.call) (xs : List (Attempt n m)) :
    let hit := OperatorExecution.Projection.execute sc b.ctx s b.call
    let next := applyCall sc b.ctx s b.call
    let rest := CodeOperatorBatch.run x.file assets next.state xs
    CodeOperatorBatch.run x.file assets s (a :: xs) =
      (rest.1,hit.isSome :: rest.2.1,payments next.receipt.flow ++ rest.2.2) := by
  cases hit : OperatorExecution.Projection.execute sc b.ctx s b.call with
  | none => simp only [CodeOperatorBatch.run,eq,applyCall,hit]; rfl
  | some result =>
    have success := eq.trans hit
    obtain ⟨_,p,_,seen,flow,_⟩ := CodeOperatorCommit.applied ok (available ok success) success
    simp only [CodeOperatorBatch.run,eq,applyCall,hit,Option.isSome_some,ite_true,seen,Option.map_some,
      Option.getD_some,flow]

theorem exactRun (ok : CodeOperatorImage.Checked x) (assets : Registry)
    (s : State n m) (xs : List (Attempt n m)) :
    let ys := adapt assets s xs
    let result := CodeOperatorHistory.run (effective assets) s ys
    CodeOperatorBatch.run x.file assets s xs =
      (result.1,result.2,packets (journal (effective assets) s ys)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [chain ok (posted ok assets s a) xs,adapt,CodeOperatorHistory.first,journal,ih,
      packets,List.flatMap_cons]

theorem localRun (ok : CodeOperatorImage.Checked x) {xs : List (Attempt n m)}
    (same : Matches assets sc s xs) :
    let result := CodeOperatorHistory.run sc s xs
    CodeOperatorBatch.run x.file assets s xs =
      (result.1,result.2,packets (journal sc s xs)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨here,later⟩ := same
    simp only [chain ok (localPost ok here) xs,CodeOperatorHistory.first,journal,ih later,
      packets,List.flatMap_cons]

end SoraSwap.CodeOperatorDefinitions
