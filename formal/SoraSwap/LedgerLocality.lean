/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Ledger

/-!
Two-run confidentiality for the principal ledger. The visible fields
need only include the inputs to each eligibility test. In particular,
crediting an account never requires observing its opening balance.
Authorization is an external decision, constrained separately.
-/
namespace SoraSwap.LedgerLocality
open Ledger

structure View (n : Nat) where
  policy : Asset → Prop
  supply : Asset → Prop
  balance : Asset → Fin n → Prop

variable {n : Nat} {v : View n} {s t l m : State n} {op : Op n} {ops : List (Op n)}
  {auth other : Admit n}

structure Agree (v : View n) (s t : State n) : Prop where
  policy : ∀ a, v.policy a → s.policy a = t.policy a
  supply : ∀ a, v.supply a → s.supply a = t.supply a
  balance : ∀ a i, v.balance a i → s.balance a i = t.balance a i

def Reads (v : View n) (op : Op n) : Prop :=
  v.policy op.asset ∧ match op.action with
    | .registerOnce => v.supply op.asset
    | .transfer src _ _ => v.balance op.asset src
    | .mint .. => True
    | .burn src _ => v.balance op.asset src ∧ v.supply op.asset

def Grants (v : View n) (auth other : Admit n) (op : Op n) :=
  ∀ s t, Agree v s t → auth s op = other t op

def Related (v : View n) : Option (State n) → Option (State n) → Prop
  | none,none => True
  | some s,some t => Agree v s t
  | _,_ => False

def Covers (v : View n) (auth other : Admit n) (ops : List (Op n)) :=
  ∀ op ∈ ops, Reads v op ∧ Grants v auth other op

theorem eligible (same : Agree v s t) (covers : Reads v op) :
    allowed s op.asset op.action = allowed t op.asset op.action := by
  obtain ⟨a,act⟩ := op
  cases act <;> simp [Reads] at covers
  · simp [allowed,same.policy _ covers.1,same.supply _ covers.2]
  · simp [allowed,same.policy _ covers.1,same.balance _ _ covers.2]
  · simp [allowed,same.policy _ covers]
  · simp [allowed,same.policy _ covers.1,same.balance _ _ covers.2.1,same.supply _ covers.2.2]

theorem changed (same : Agree v s t) (one : step auth s op = some l)
    (two : step other t op = some m) : Agree v l m := by
  unfold step at one two
  split at one <;> try contradiction
  split at two <;> try contradiction
  cases one
  cases two
  refine ⟨fun a h => ?_,fun a h => ?_,fun a i h => ?_⟩
  · change (if a = op.asset then nextPolicy (s.policy a) op.action else s.policy a) =
      (if a = op.asset then nextPolicy (t.policy a) op.action else t.policy a)
    rw [same.policy a h]
  · change (if a = op.asset then s.supply a - destroyed op.action + issued op.action else s.supply a) =
      (if a = op.asset then t.supply a - destroyed op.action + issued op.action else t.supply a)
    rw [same.supply a h]
  · change (if a = op.asset then s.balance a i - debit i op.action + credit i op.action
             else s.balance a i) =
      (if a = op.asset then t.balance a i - debit i op.action + credit i op.action
             else t.balance a i)
    rw [same.balance a i h]

theorem single (same : Agree v s t) (reads : Reads v op) (grant : Grants v auth other op) :
    Related v (step auth s op) (step other t op) := by
  have eq : (step auth s op).isSome = (step other t op).isSome := by
    simp only [step,grant s t same,eligible same reads]
    split <;> rfl
  cases a : step auth s op <;> cases b : step other t op <;> rw [a,b] at eq
  · exact True.intro
  · contradiction
  · contradiction
  · exact changed same a b

theorem batch (same : Agree v s t) (covers : Covers v auth other ops) :
    Related v (run auth s ops) (run other t ops) := by
  induction ops generalizing s t with
  | nil => exact same
  | cons head tail ih =>
    obtain ⟨can,grant⟩ := covers head (by simp)
    have here := single same can grant
    simp only [run]
    cases a : step auth s head <;> cases b : step other t head <;> rw [a,b] at here
    · exact True.intro
    · exact False.elim here
    · exact False.elim here
    · exact ih here (fun op mem => covers op (List.mem_cons_of_mem _ mem))

theorem status {l r : Option (State n)} (related : Related v l r) :
    l.isSome = r.isSome := by
  cases l <;> cases r <;> simp [Related] at *

/-- The union of fields used by the built-in tests. An external policy
can require additional fields, for example a separate supply cap. -/
def fields (ops : List (Op n)) : View n where
  policy a := ∃ op ∈ ops, op.asset = a
  supply a := ∃ op ∈ ops, op.asset = a ∧ match op.action with
    | .registerOnce | .burn .. => True
    | _ => False
  balance a i := ∃ op ∈ ops, op.asset = a ∧ match op.action with
    | .transfer src _ _ | .burn src _ => src = i
    | _ => False

def Contains (v w : View n) :=
  (∀ a, w.policy a → v.policy a) ∧ (∀ a, w.supply a → v.supply a) ∧
    ∀ a i, w.balance a i → v.balance a i

theorem footprint : Contains v (fields ops) ↔ ∀ op ∈ ops, Reads v op := by
  constructor
  · rintro ⟨policy,supply,balance⟩ ⟨a,action⟩ mem
    refine ⟨policy a ⟨_,mem,rfl⟩,?_⟩
    cases action with
    | registerOnce => exact supply a ⟨_,mem,rfl,trivial⟩
    | mint => exact True.intro
    | transfer src dst q => exact balance a src ⟨_,mem,rfl,rfl⟩
    | burn src q => exact ⟨balance a src ⟨_,mem,rfl,rfl⟩,supply a ⟨_,mem,rfl,trivial⟩⟩
  · intro h
    refine ⟨?_,?_,?_⟩
    · rintro _ ⟨op,mem,rfl⟩
      exact (h op mem).1
    · rintro _ ⟨⟨a,action⟩,mem,rfl,hit⟩
      have needed := (h _ mem).2
      cases action <;> simp_all
    · rintro _ i ⟨⟨a,action⟩,mem,rfl,hit⟩
      have needed := (h _ mem).2
      cases action <;> simp_all

theorem prefixes (same : Agree v s t) (covers : Covers v auth other ops)
    {xs : List (Op n)} (cut : List.IsPrefix xs ops) :
    Related v (run auth s xs) (run other t xs) ∧
      (run auth s xs).isSome = (run other t xs).isSome := by
  have trace := batch same (ops := xs) (fun o mem => covers o (cut.subset mem))
  exact ⟨trace,status trace⟩

end SoraSwap.LedgerLocality
