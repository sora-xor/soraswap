/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PathCounts

/-!
Check the public receipt using only the entry inventory, count ranges
and seven supply policies. A failed call has an empty view. A committed
empty call must separately pass the zero-count test in the private audit.
-/
namespace SoraSwap.PathReceipt
open AssetAccess (Entry Op)
open AssetPath (Observation Rule kinds posted views)
open AssetTrace (Invocation execute)
open PathCounts (permits Checked)

def check (entries : List Entry) (v : Observation) :=
  entries.contains v.1 && (v.2.isEmpty || permits v.1.name v.2)

def review (entries : List Entry) (obs : List Observation) := obs.all (check entries)

variable {entries : List Entry} {table : List Rule} {obs : List Observation}
  {n : Nat} {s t : Ledger.State n} {x : Invocation n} {xs l tail : List (Invocation n)}

theorem checked {v : Observation} :
    check entries v = true ↔ v.1 ∈ entries ∧ (v.2 = [] ∨ permits v.1.name v.2 = true) := by
  simp [check]

theorem equivalent (c : Checked entries table) (obs : List Observation) :
    review entries obs = AssetPath.review table obs := by
  apply Bool.eq_iff_iff.mpr
  rw [review,AssetPath.review,List.all_eq_true,List.all_eq_true]
  apply forall_congr'
  intro v
  apply forall_congr'
  intro _
  rw [checked]
  split
  · rename_i empty
    simp only [List.isEmpty_iff.mp empty,true_or,and_true,← c.routes.inventory,List.mem_map,
      List.any_eq_true,decide_eq_true_eq]
  · rename_i nonempty
    rw [c.matches]
    simp [List.isEmpty_iff] at nonempty
    simp [nonempty]

theorem receipt_iff (c : Checked entries table) :
    (AssetPath.internal table s xs && review entries (views s xs)) = true ↔
    AssetTrace.Mapped entries xs ∧
      ∀ a x b t, xs = a ++ x :: b → Ledger.run x.auth (execute s a) x.ops = some t →
        permits x.entry.name (kinds x.ops) = true := by
  rw [equivalent c,← AssetPath.audit,c.routes.audit_iff]
  constructor
  · rintro ⟨mapped,paths⟩
    exact ⟨mapped,fun a x b t split run =>
      ((c.matches ..).mp (AssetPath.matches_iff.mpr (paths a x b t split run))).2⟩
  rintro ⟨mapped,accepted⟩
  refine ⟨mapped,?_⟩
  intro a x b t split run
  have mem : x ∈ xs := by rw [split]; simp
  exact AssetPath.matches_iff.mp ((c.matches ..).mpr
    ⟨(mapped x mem).1,accepted a x b t split run⟩)

theorem remaining (pass : AssetPath.audit table s xs = true) (split : xs = l ++ x :: tail) :
    AssetPath.audit table (execute s l) (x :: tail) = true := by
  subst xs
  induction l generalizing s with
  | nil => exact pass
  | cons _ _ ih => exact ih (AssetPath.audit_cons.mp pass).2

theorem success (c : Checked entries table) (pass : AssetPath.audit table s xs = true)
    (split : xs = l ++ x :: tail) (run : Ledger.run x.auth (execute s l) x.ops = some t) :
    permits x.entry.name (kinds x.ops) = true :=
  ((c.matches ..).mp (AssetPath.matches_iff.mpr (AssetPath.committed pass split run))).2

/-- An observed zero at a mandatory writer proves that the run failed,
    even though no success flag was included in the public receipt. -/
theorem mandatory (c : Checked entries table) (pass : AssetPath.audit table s xs = true)
    (split : xs = l ++ x :: tail) (required : permits x.entry.name [] = false) :
    (posted (execute s l) x).2 = [] ↔ Ledger.run x.auth (execute s l) x.ops = none := by
  cases run : Ledger.run x.auth (execute s l) x.ops with
  | none => simp [posted,run]
  | some t =>
    have positive := success c pass split run
    simp only [posted,run,Option.isSome_some,ite_true,reduceCtorEq,iff_false]
    intro empty
    rw [empty,required] at positive
    contradiction

end SoraSwap.PathReceipt
