/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FundingLedger

/-!
An exact decision for ledger admission. Separate balance and supply
shortfalls from host authorization, issuance policy, registration at
zero supply and positivity. Host grants may inspect the entire state.
-/
namespace SoraSwap.FundingAdmission

open Ledger (State Op Admit step run commit allowed)
open FundingLedger (book change required amount check Funded Cell)
variable {n : Nat} {s t : State n} {auth : Admit n} {o : Op n} {xs ys : List (Op n)}

def terms (s : State n) (o : Op n) : Bool :=
  match o.action with
  | .registerOnce => decide (s.policy o.asset = .absent ∧ s.supply o.asset = 0)
  | .transfer _ _ q | .burn _ q => decide (s.policy o.asset ≠ .absent ∧ 0 < q)
  | .mint _ q => decide ((s.policy o.asset = .once ∨ s.policy o.asset = .unlimited) ∧ 0 < q)

def permits (auth : Admit n) (s : State n) : List (Op n) → Bool
  | [] => true
  | o :: rest => auth s o && terms s o && permits auth (book s [o]) rest

def accept (auth : Admit n) (s : State n) (xs : List (Op n)) :=
  check s xs && permits auth s xs

def post (auth : Admit n) (s : State n) (xs : List (Op n)) :=
  if accept auth s xs then book s xs else s

theorem one : allowed s o.asset o.action = true ↔ Funded s [o] ∧ terms s o = true := by
  rw [← FundingLedger.check_iff]
  cases o with
  | mk a action =>
    cases action <;> simp [allowed,terms,check,FundingLedger.debits,required,FundingLedger.single,
      amount,change,Ledger.debit,Ledger.destroyed,and_comm,and_left_comm,and_assoc]

theorem update (ok : step auth s o = some t) : t = book s [o] := by
  unfold step at ok
  split at ok
  · cases ok
    have changeSupply (a) :
        FundingPlan.close (FundingPlan.total (change (Cell.supply a)) [o]) (s.supply a) =
        if a = o.asset then s.supply a - Ledger.destroyed o.action + Ledger.issued o.action
        else s.supply a := by
      rw [FundingLedger.single]
      by_cases eq : a = o.asset <;> simp [change,eq,FundingPlan.close,FundingPlan.empty]
    have changeBalance (a i) :
        FundingPlan.close (FundingPlan.total (change (Cell.balance a i)) [o]) (s.balance a i) =
        if a = o.asset then s.balance a i - Ledger.debit i o.action + Ledger.credit i o.action
        else s.balance a i := by
      rw [FundingLedger.single]
      by_cases eq : a = o.asset <;> simp [change,eq,FundingPlan.close,FundingPlan.empty]
    simp only [book,changeSupply,changeBalance]
    rfl
  · contradiction

theorem step_iff :
    step auth s o = some t ↔
      Funded s [o] ∧ auth s o = true ∧ terms s o = true ∧ t = book s [o] := by
  constructor
  · intro ok
    have same := update ok
    unfold step at ok
    split at ok
    · rename_i passed
      rw [Bool.and_eq_true,one] at passed
      exact ⟨passed.2.1,passed.1,passed.2.2,same⟩
    · contradiction
  · rintro ⟨enough,grant,rule,rfl⟩
    have someStep : (step auth s o).isSome = true := by
      simp [step,grant,one.mpr ⟨enough,rule⟩]
    obtain ⟨v,eq⟩ := Option.isSome_iff_exists.mp someStep
    exact eq.trans (congrArg some (update eq))

theorem run_iff :
    run auth s xs = some t ↔ Funded s xs ∧ permits auth s xs = true ∧ t = book s xs := by
  induction xs generalizing s with
  | nil =>
    have enough : Funded s [] := fun _ => Nat.zero_le _
    simp [run,permits,enough,FundingLedger.empty,eq_comm]
  | cons o xs ih =>
    rw [run,Option.bind_eq_some_iff,permits,Bool.and_eq_true,Bool.and_eq_true]
    constructor
    · rintro ⟨v,first,rest⟩
      obtain ⟨front,grant,rule,rfl⟩ := step_iff.mp first
      obtain ⟨back,grants,rfl⟩ := ih.mp rest
      have full : Funded s ([o] ++ xs) := FundingLedger.split.mpr ⟨front,back⟩
      exact ⟨full,⟨⟨grant,rule⟩,grants⟩,(FundingLedger.append full).symm⟩
    · rintro ⟨enough,⟨⟨grant,rule⟩,grants⟩,rfl⟩
      have full : Funded s ([o] ++ xs) := enough
      obtain ⟨front,back⟩ := FundingLedger.split.mp full
      exact ⟨_,step_iff.mpr ⟨front,grant,rule,rfl⟩,ih.mpr ⟨back,grants,FundingLedger.append full⟩⟩

theorem decision : run auth s xs = some t ↔ accept auth s xs = true ∧ t = book s xs := by
  rw [run_iff,accept,Bool.and_eq_true,FundingLedger.check_iff,and_assoc]

theorem failed : run auth s xs = none ↔ check s xs = false ∨ permits auth s xs = false := by
  cases result : run auth s xs with
  | none =>
    have bad : accept auth s xs ≠ true := fun ok => by
      have yes := decision.mpr ⟨ok,rfl⟩
      rw [result] at yes
      contradiction
    rw [iff_true_intro rfl,true_iff]
    exact Bool.and_eq_false_iff.mp (Bool.eq_false_iff.mpr bad)
  | some t =>
    obtain ⟨funded,grants,_⟩ := run_iff.mp result
    simp [FundingLedger.check_iff.mpr funded,grants]

theorem atomic (auth : Admit n) (s : State n) (xs : List (Op n)) :
    commit auth s xs = post auth s xs := by
  unfold commit post
  cases result : run auth s xs with
  | none =>
    have no := failed.mp result
    rcases no with short | grant <;> simp_all [accept]
  | some t =>
    obtain ⟨ok,rfl⟩ := decision.mp result
    simp [ok]

theorem denied (bad : ¬ Funded s xs) : run auth s xs = none ∧ commit auth s xs = s := by
  have no : check s xs = false :=
    Bool.eq_false_iff.mpr fun ok => bad (FundingLedger.check_iff.mp ok)
  exact ⟨failed.mpr (.inl no),by simp [atomic,post,accept,no]⟩

end SoraSwap.FundingAdmission
