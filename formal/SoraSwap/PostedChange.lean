/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PostedHistory

/-!
Recover a committed nonempty invocation from a change to a selected
observation of any posted product replay. The witness includes the exact
prefix, its ledger, its replayed state and the actual host admission.
-/
namespace SoraSwap.PostedChange
open PostedHistory (Batch posted scan batch)
open MultiSigner (Step Call ledger)
open SignerTimeline (Population)
open Ledger (State)

variable {n : Nat} {p : Population} {α β : Type} {s : State n} {a z : α}
  {f : α → Batch n → Option α} {xs : List (Step p n)}

private theorem singleton {y : Step p n} (ok : scan f a (posted s [y]) = some z)
    (different : a ≠ z) :
    ∃ x t, y = .invoke x ∧ x.inv.ops ≠ [] ∧
      Ledger.run x.inv.auth s x.inv.ops = some t ∧ f a (batch x) = some z := by
  cases y with
  | observe e =>
    exfalso
    apply different
    apply Option.some.inj
    cases e with
    | send j event => cases event <;> exact ok
    | _ => exact ok
  | invoke x =>
    change scan _ _ ((EffectAudit.batches s [.invoke x]).map batch) = some z at ok
    rw [EffectAudit.batches] at ok
    cases ran : Ledger.run x.inv.auth s x.inv.ops with
    | none => rw [ran] at ok; exact False.elim (different (Option.some.inj ok))
    | some t =>
      rw [ran] at ok
      by_cases empty : x.inv.ops = []
      · simp [empty,EffectAudit.batches,scan] at ok
        contradiction
      exact ⟨x,t,rfl,empty,ran,by
        simpa [List.isEmpty_iff,empty,EffectAudit.batches,scan] using ok⟩

theorem witness (view : α → β)
    (ok : scan f a (posted s xs) = some z) (different : view a ≠ view z) :
    ∃ l x r u v t, xs = l ++ .invoke x :: r ∧
      scan f a (posted s l) = some u ∧ view u = view a ∧ view u ≠ view v ∧
      x.inv.ops ≠ [] ∧ Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t ∧
      f u (batch x) = some v ∧ scan f v (posted t r) = some z := by
  induction xs generalizing a s with
  | nil => exact False.elim (different (congrArg view (Option.some.inj ok)))
  | cons y ys ih =>
    obtain ⟨b,first,rest⟩ := PostedHistory.cut ok (l := [y]) (r := ys) rfl
    by_cases same : view a = view b
    · obtain ⟨l,x,r,u,v,t,split,prior,eq,change,active,ran,one,later⟩ :=
        ih rest (fun eq => different (same.trans eq))
      refine ⟨y :: l,x,r,u,v,t,by rw [split]; rfl,?_,eq.trans same.symm,change,active,?_,one,later⟩
      · change scan f a (posted s ([y] ++ l)) = some u
        rw [PostedHistory.append,PostedHistory.scan_append,first]
        exact prior
      cases y <;> exact ran
    obtain ⟨x,t,rfl,active,ran,one⟩ := singleton first (fun eq => same (congrArg view eq))
    refine ⟨[],x,ys,a,b,t,rfl,rfl,rfl,same,active,ran,one,?_⟩
    change scan f b (posted (Ledger.commit x.inv.auth s x.inv.ops) ys) = some z at rest
    rwa [Ledger.commit,ran] at rest

end SoraSwap.PostedChange
