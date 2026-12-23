/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Ledger

/-! Locate the first rejected principal operation. The state in a report
is tentative. The committed state remains the opening state. -/
namespace SoraSwap.FirstRejection
open Ledger (Admit State Op allowed step run commit)

structure Report (n : Nat) where
  index : Nat
  op : Op n
  before : State n

variable {n : Nat} {auth : Admit n} {s before next : State n} {ops : List (Op n)}
  {op other : Op n} {i j : Nat}

def first (auth : Admit n) (s : State n) : List (Op n) → Option (Report n)
  | [] => none
  | x :: xs =>
    match step auth s x with
    | none => some ⟨0,x,s⟩
    | some u => (first auth u xs).map fun r => {r with index := r.index + 1}

def At (auth : Admit n) (s : State n) (ops : List (Op n))
    (i : Nat) (op : Op n) (before : State n) :=
  ops[i]? = some op ∧ run auth s (ops.take i) = some before ∧
    (auth before op = false ∨ allowed before op.asset op.action = false)

theorem denied : step auth s op = none ↔
    auth s op = false ∨ allowed s op.asset op.action = false := by
  cases h : auth s op <;> simp [step,h]

theorem first_iff : first auth s ops = some ⟨i,op,before⟩ ↔ At auth s ops i op before := by
  induction ops generalizing s i with
  | nil => simp [first,At]
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [At,List.getElem?_cons_zero,List.take_zero,run,Option.some.injEq,← denied]
      cases applyOp : step auth s x with
      | none =>
        simp only [first,applyOp,Option.some.injEq,Report.mk.injEq,true_and]
        exact ⟨fun ⟨a,b⟩ => ⟨a,b,by rw [← a,← b,applyOp]⟩,fun ⟨a,b,_⟩ => ⟨a,b⟩⟩
      | some u =>
        simp only [first,applyOp,Option.map_eq_some_iff,Report.mk.injEq,Nat.succ_ne_zero,false_and,
          and_false,exists_false,false_iff]
        rintro ⟨rfl,rfl,fail⟩
        rw [applyOp] at fail
        contradiction
    | succ i =>
      cases applyOp : step auth s x with
      | none => simp [first,applyOp,At,run]
      | some u =>
        simp only [first,applyOp,At,List.getElem?_cons_succ,List.take_succ_cons,run,Option.bind_some]
        change _ ↔ At auth u xs i op before
        rw [← ih]
        cases h : first auth u xs with
        | none => simp
        | some r =>
          cases r
          simp

theorem success : first auth s ops = none ↔ ∃ t, run auth s ops = some t := by
  induction ops generalizing s with
  | nil => simp [first,run]
  | cons x xs ih =>
    cases h : step auth s x <;> simp only [first,run,h,Option.bind_none,Option.bind_some,
      Option.map_eq_none_iff] <;> simp [ih]

theorem failure : run auth s ops = none ↔ ∃ i op before, At auth s ops i op before := by
  constructor
  · intro fail
    cases h : first auth s ops with
    | none =>
      obtain ⟨_,ok⟩ := success.mp h
      rw [fail] at ok
      contradiction
    | some r =>
      obtain ⟨i,op,before⟩ := r
      exact ⟨i,op,before,first_iff.mp h⟩
  · rintro ⟨i,op,before,hit⟩
    cases h : run auth s ops with
    | none => rfl
    | some t =>
      have no := success.mpr ⟨t,h⟩
      rw [first_iff.mpr hit] at no
      contradiction

theorem clean : (∃ t, run auth s ops = some t) ↔ ¬ ∃ i op before, At auth s ops i op before := by
  rw [← failure]
  cases run auth s ops <;> simp

theorem rollback (hit : At auth s ops i op before) : commit auth s ops = s := by
  rw [commit,failure.mpr ⟨i,op,before,hit⟩]
  rfl

theorem unique (one : At auth s ops i op before) (two : At auth s ops j other next) :
    i = j ∧ op = other ∧ before = next := by
  exact Report.mk.inj (Option.some.inj ((first_iff.mpr one).symm.trans (first_iff.mpr two)))

theorem prefix_iff : At auth s (ops.take j) i op before ↔ At auth s ops i op before ∧ i < j := by
  by_cases lt : i < j
  · simp only [At,List.getElem?_take,lt,ite_true,List.take_take,Nat.min_eq_left (Nat.le_of_lt lt),and_true]
  · simp [At,List.getElem?_take,lt]

/-- Exactly the prefixes containing the failed instruction are rejected. -/
theorem cutoff (hit : At auth s ops i op before) (j : Nat) :
    run auth s (ops.take j) = none ↔ i < j := by
  rw [failure]
  constructor
  · rintro ⟨k,x,u,found⟩
    obtain ⟨loc,lt⟩ := prefix_iff.mp found
    rwa [(unique hit loc).1]
  · exact fun lt => ⟨i,op,before,prefix_iff.mpr ⟨hit,lt⟩⟩

def Invalid (s : State n) (op : Op n) : Prop :=
  match op.action with
  | .registerOnce => s.policy op.asset ≠ .absent ∨ s.supply op.asset ≠ 0
  | .transfer src _ q => s.policy op.asset = .absent ∨ q = 0 ∨ s.balance op.asset src < q
  | .mint _ q => s.policy op.asset = .absent ∨ s.policy op.asset = .closed ∨ q = 0
  | .burn src q => s.policy op.asset = .absent ∨ q = 0 ∨
      s.balance op.asset src < q ∨ s.supply op.asset < q

theorem invalid_iff : allowed s op.asset op.action = false ↔ Invalid s op := by
  obtain ⟨a,act⟩ := op
  cases act <;> cases h : s.policy a <;> simp [Invalid,allowed,h] <;> omega

theorem cause (hit : At auth s ops i op before) :
    auth before op = false ∨ Invalid before op := by
  exact hit.2.2.imp_right invalid_iff.mp

end SoraSwap.FirstRejection
