/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrincipalSettlement

/-!
A principal journal loses the distinction between a committed zero-payment
call and a rejected attempt. Keep the host outcome for each invocation.
The host must supply every outcome, especially for an empty effect list.
A nonempty outcome must also agree with atomic ledger execution.
-/
namespace SoraSwap.NoticeTrace
open MultiSigner (Step Call ledger)
open SignerTimeline (Population Event)
open PostedHistory (Batch batch posted scan)
variable {n : Nat} {p : Population} {s t : Ledger.State n} {x : Call n}

inductive Entry (p : Population) (n : Nat) where
  | observe (event : Event p)
  | invoke (call : Call n) (committed : Bool)

def steps (xs : List (Entry p n)) := xs.map fun
  | .observe e => Step.observe e
  | .invoke c _ => .invoke c

def notices (xs : List (Entry p n)) := xs.filterMap fun
  | .invoke c true => some (batch c)
  | _ => none

def consistent (s : Ledger.State n) : List (Entry p n) → Bool
  | [] => true
  | .observe _ :: xs => consistent s xs
  | .invoke c true :: xs =>
    (Ledger.run c.inv.auth s c.inv.ops).any fun t => consistent t xs
  | .invoke c false :: xs =>
    (c.inv.ops.isEmpty || (Ledger.run c.inv.auth s c.inv.ops).isNone) && consistent s xs

variable {xs l r : List (Entry p n)}

theorem append (s : Ledger.State n) (l r : List (Entry p n)) :
    consistent s (l ++ r) = (consistent s l && consistent (ledger s (steps l)) r) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | observe => exact ih s
    | invoke x ok =>
      change consistent s (.invoke x ok :: (l ++ r)) =
        (consistent s (.invoke x ok :: l) &&
          consistent (ledger (Ledger.commit x.inv.auth s x.inv.ops) (steps l)) r)
      cases ok
      · by_cases empty : x.inv.ops = []
        · simp [consistent,empty,Ledger.commit,Ledger.run,ih]
        · cases paid : Ledger.run x.inv.auth s x.inv.ops <;>
            simp [consistent,List.isEmpty_eq_false_iff.mpr empty,Ledger.commit,paid,ih]
      · cases paid : Ledger.run x.inv.auth s x.inv.ops <;>
          simp [consistent,Ledger.commit,paid,ih]

theorem occurrence (ok : consistent s xs = true) (loc : xs = l ++ .invoke x true :: r) :
    consistent s l = true ∧ ∃ t,
      Ledger.run x.inv.auth (ledger s (steps l)) x.inv.ops = some t ∧ consistent t r = true := by
  rw [loc,append,consistent,Bool.and_eq_true,Option.any_eq_true] at ok
  exact ok

theorem rejected (ok : consistent s xs = true) (loc : xs = l ++ .invoke x false :: r) :
    (x.inv.ops = [] ∨ Ledger.run x.inv.auth (ledger s (steps l)) x.inv.ops = none) ∧
    ledger s (steps xs) = ledger s (steps (l ++ r)) ∧ notices xs = notices (l ++ r) := by
  have guard := ok
  rw [loc,append,consistent] at guard
  have no : x.inv.ops = [] ∨ Ledger.run x.inv.auth (ledger s (steps l)) x.inv.ops = none := by
    simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guard).2).1
  refine ⟨no,?_,by simp [loc,notices]⟩
  have same : Ledger.commit x.inv.auth (ledger s (steps l)) x.inv.ops = ledger s (steps l) := by
    rcases no with h | h <;> simp [Ledger.commit,h,Ledger.run]
  have split (a b : List (Entry p n)) : steps (a ++ b) = steps a ++ steps b := List.map_append
  rw [loc,split,split,SharedSeries.ledger_append,SharedSeries.ledger_append]
  exact congrArg (fun z => ledger z (steps r)) same

theorem positive (ok : consistent s xs = true) :
    (notices xs).filter (fun b => !b.ops.isEmpty) = posted s (steps xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | observe e =>
      rw [show steps (.observe e :: xs) = [.observe e] ++ steps xs from rfl,
        PostedHistory.append]
      have no : posted s ([.observe e] : List (Step p n)) = [] := by
        cases e <;> try rfl
        rename_i _ send
        cases send <;> rfl
      rw [no,List.nil_append]
      exact ih ok
    | invoke x flag =>
      rw [show steps (.invoke x flag :: xs) = [.invoke x] ++ steps xs from rfl,
        PostedHistory.append]
      have first : posted s ([.invoke x] : List (Step p n)) =
          if (Ledger.run x.inv.auth s x.inv.ops).isSome && !x.inv.ops.isEmpty then [batch x] else [] := by
        change (EffectAudit.batches s [.invoke x]).map batch = _
        cases paid : Ledger.run x.inv.auth s x.inv.ops <;>
          cases e : x.inv.ops.isEmpty <;> simp [EffectAudit.batches,paid,e]
      rw [first]
      change _ = _ ++ posted (Ledger.commit x.inv.auth s x.inv.ops) (steps xs)
      cases flag
      · obtain ⟨no,tail⟩ := Bool.and_eq_true_iff.mp ok
        change (notices xs).filter _ = _
        rw [ih tail]
        rcases Bool.or_eq_true_iff.mp no with h | h
        · have empty := List.isEmpty_iff.mp h
          simp [Ledger.commit,empty,Ledger.run]
        · simp [Ledger.commit,Option.isNone_iff_eq_none.mp h]
      · obtain ⟨t,paid,tail⟩ := (Option.any_eq_true _ _).mp ok
        change (batch x :: notices xs).filter _ = _
        rw [List.filter_cons,ih tail]
        cases empty : x.inv.ops.isEmpty <;> simp [batch,Ledger.commit,paid,empty]

variable {α : Type} {f : α → Batch n → Option α} {u v : α}

theorem cut (ok : scan f u (notices xs) = some v) (loc : xs = l ++ r) :
    ∃ w, scan f u (notices l) = some w ∧ scan f w (notices r) = some v := by
  rw [loc,show notices (l ++ r) = notices l ++ notices r from List.filterMap_append,
    PostedHistory.scan_append] at ok
  exact Option.bind_eq_some_iff.mp ok

theorem atCall (ok : scan f u (notices xs) = some v) (loc : xs = l ++ .invoke x true :: r) :
    ∃ a b, scan f u (notices l) = some a ∧ f a (batch x) = some b ∧ scan f b (notices r) = some v := by
  obtain ⟨a,pre,tail⟩ := cut ok loc
  obtain ⟨b,one,rest⟩ := Option.bind_eq_some_iff.mp tail
  exact ⟨a,b,pre,one,rest⟩

theorem preserves (P : α → Ledger.State n → Prop)
    (advance : ∀ a b (x : Call n) s t, P a s →
      Ledger.run x.inv.auth s x.inv.ops = some t → f a (batch x) = some b → P b t)
    (initial : P u s) (status : consistent s xs = true)
    (ok : scan f u (notices xs) = some v) : P v (ledger s (steps xs)) := by
  induction xs generalizing s u with
  | nil => cases ok; exact initial
  | cons a xs ih =>
    cases a with
    | observe => exact ih initial status ok
    | invoke x done =>
      change P v (ledger (Ledger.commit x.inv.auth s x.inv.ops) (steps xs))
      cases done
      · obtain ⟨no,tail⟩ := Bool.and_eq_true_iff.mp status
        have same : Ledger.commit x.inv.auth s x.inv.ops = s := by
          rcases Bool.or_eq_true_iff.mp no with empty | fail
          · simp [Ledger.commit,List.isEmpty_iff.mp empty,Ledger.run]
          · simp [Ledger.commit,Option.isNone_iff_eq_none.mp fail]
        rw [same]
        exact ih initial tail ok
      · obtain ⟨t,moved,tail⟩ := (Option.any_eq_true _ _).mp status
        obtain ⟨b,one,rest⟩ := Option.bind_eq_some_iff.mp ok
        rw [Ledger.commit,moved,Option.getD_some]
        exact ih (advance _ _ x _ _ initial moved one) tail rest

end SoraSwap.NoticeTrace
