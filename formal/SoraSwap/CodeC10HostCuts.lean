/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10HostCapture

/-!
Intermediate observations of a submission, including prefixes before a
later refusal. Only the full input sequence needs the checked capture.
No claim that its arbitrary prefixes are independently signed histories.
-/
namespace SoraSwap.CodeC10HostCuts
open CodeC10HostQueue
open CodeC10HostBatch
open CodeC10HostFrame (Word)
open CodeC10HostPrivacy (SamePublic)
open CodeC10HostCapture (actual)
open CodeC10HostLimits (suffix)
open CodeC10Queue (Catalog Valid rollback lookup)
open CodeC10Exposure (Run Checked Literals ops)
open CodeC10Events (service Admitted observed)

variable {n : Nat} {xs ys : List (Input n)} {os : List (Ledger.Op n)}
  {ρ : AssetInstruction.Resolution n}

theorem recorded (h : CodePublicLog.Recording ρ os ((xs.map Input.event).map service)) (k : Nat) :
    CodePublicLog.Recording ρ (os.take k) (((xs.take k).map Input.event).map service) ∧
    effects (xs.take k) (os.take k) = (effects xs os).take k := by
  induction k generalizing xs os with
  | zero => exact ⟨.nil,rfl⟩
  | succ k ih =>
    cases xs with
    | nil => cases h; exact ⟨.nil,rfl⟩
    | cons i xs =>
      cases h with
      | cons head rest =>
        obtain ⟨recorder,eq⟩ := ih rest
        exact ⟨.cons head recorder,congrArg (List.cons _) eq⟩

variable {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {r u : Run n Word} {names : CodePublicFrame.Names n}
  {lit : Literals} {query : Option Catalog} {fees : Pricing n} {s t : State n} {gs : List Nat}

theorem staged (ok : CodeC10Coverage.Verified files bundle table)
    (h : Checked files bundle names lit r) (events : xs.map Input.event = r.calls)
    (ready : prepared r.d.resolve xs) (valid : Valid change s.queued) (k : Nat) :
    run query fees s (xs.take k) = stage query fees s ((effects xs (ops r)).take k) := by
  obtain ⟨recorder,eq⟩ := recorded (CodeC10HostAudit.recording ok h events) k
  have all : Admitted files (xs.map Input.event) := by rw [events]; exact h.valid
  rw [← eq]
  refine same ok ?_ (fun i m => ready i (List.mem_of_mem_take m)) recorder valid
  rw [List.map_take]
  exact fun e m => all e (List.mem_of_mem_take m)

theorem retained (ok : CodeC10Coverage.Verified files bundle table)
    (h : Checked files bundle names lit r) (events : xs.map Input.event = r.calls)
    (ready : prepared r.d.resolve xs) (valid : Valid change s.queued) {k : Nat}
    (sent : run query fees s (xs.take k) = some (t,gs)) :
    (suffix s t).mapM (fun e => project e.instruction) = some ((ops r).take k) ∧
    let back := rollback t.queued s.queued.items.length
    back.items = s.queued.items ∧ Valid change back ∧
    ∀ base, lookup change base back = lookup change base s.queued := by
  rw [staged ok h events ready valid] at sent
  obtain ⟨v,eq,_⟩ := ordered sent valid
  obtain ⟨recorder,projected⟩ := recorded (CodeC10HostAudit.recording ok h events) k
  have pre : List.IsPrefix s.queued.items t.queued.items := ⟨_,eq.symm⟩
  have undo := fun base => CodeC10Queue.restored (s := base) valid v pre
  have back := undo (fun _ => none)
  refine ⟨?_,back.1,back.2.1,fun base => (undo base).2.2⟩
  rw [suffix,eq,List.drop_left,← projected]
  exact projects recorder

theorem noRecovery {tail : List (Input n)} (failed : run query fees s xs = none) :
    run query fees s (xs ++ tail) = none := by
  induction xs generalizing s with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.cons_append,run]
    rw [run] at failed
    cases step : submit query fees s x with
    | none => rfl
    | some pair =>
      obtain ⟨u,g⟩ := pair
      rw [step] at failed
      simp only [Option.bind_eq_bind,Option.bind_some] at failed ⊢
      cases next : run query fees u xs with
      | none => rw [ih next]; rfl
      | some pair => rw [next] at failed; contradiction

def First (query : Option Catalog) (fees : Pricing n) (s : State n)
    (xs : List (Input n)) (k : Nat) :=
  (run query fees s (xs.take k)).isSome = true ∧ run query fees s (xs.take (k+1)) = none

theorem independent (ok : CodeC10Coverage.Verified files bundle table)
    (a : Checked files bundle names lit r) (b : Checked files bundle names lit u)
    (left : xs.map Input.event = r.calls) (right : ys.map Input.event = u.calls)
    (l : prepared r.d.resolve xs) (h : prepared u.d.resolve ys)
    (valid : Valid change s.queued) (fixed : SamePublic r u xs ys) (k : Nat) :
    run query fees s (xs.take k) = run query fees s (ys.take k) ∧
    actual query fees s (xs.take k) = actual query fees s (ys.take k) ∧
    (First query fees s xs k ↔ First query fees s ys k) := by
  have rows := (CodeC10HostPrivacy.observable ok a b left right).mpr fixed
  have step (j : Nat) : run query fees s (xs.take j) = run query fees s (ys.take j) := by
    rw [staged ok a left l valid,staged ok b right h valid,rows]
  have packets : r.calls.map observed = u.calls.map observed := by
    rw [← CodeC10Exposure.predict ok a,← CodeC10Exposure.predict ok b,fixed.2.1,fixed.2.2]
  exact ⟨step _,by simp only [actual,step,List.map_take,left,right,packets],
    by simp only [First,step]⟩

theorem stopped {i j : Nat} (failed : run query fees s (xs.take i) = none) (le : i ≤ j) :
    run query fees s (xs.take j) = none := by
  have first : run query fees s ((xs.take j).take i) = none := by
    rw [List.take_take,Nat.min_eq_left le,failed]
  simpa using noRecovery (tail := (xs.take j).drop i) first

theorem failure (failed : run query fees s xs = none) :
    ∃ k, k < xs.length ∧ First query fees s xs k ∧
      ∀ j, First query fees s xs j → j = k := by
  have existsFirst (m : Nat) (reject : run query fees s (xs.take m) = none) :
      ∃ k, k < m ∧ First query fees s xs k := by
    induction m with
    | zero => simp [run] at reject
    | succ m ih =>
      cases prev : run query fees s (xs.take m) with
      | some _ => exact ⟨m,Nat.lt_succ_self _,by rw [First,prev]; exact ⟨rfl,reject⟩⟩
      | none =>
        obtain ⟨k,lt,first⟩ := ih prev
        exact ⟨k,by omega,first⟩
  obtain ⟨k,lt,first⟩ := existsFirst xs.length (by simpa using failed)
  refine ⟨k,lt,first,?_⟩
  intro j other
  rcases Nat.lt_trichotomy j k with low | eq | high
  · have ok := first.1
    rw [stopped other.2 low] at ok
    contradiction
  · exact eq
  · have ok := other.1
    rw [stopped first.2 high] at ok
    contradiction

end SoraSwap.CodeC10HostCuts
