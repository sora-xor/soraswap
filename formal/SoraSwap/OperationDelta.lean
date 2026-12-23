/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FundingAdmission

/-!
Characterize a single principal operation by its funded balance and
supply equations, policy transition, host grant and unchanged assets.
An occurrence is identified by its exact prefix and suffix, even when
a batch contains identical operations.
-/
namespace SoraSwap.OperationDelta
open Ledger (State Asset Op Admit Backed debit credit destroyed issued step run commit)

variable {n : Nat} {auth : Admit n} {s t u v u' v' : State n} {op : Op n}
  {first last ops : List (Op n)}

/-- All local rules except funding. Registration creates a one-use
    policy only on an absent definition with zero opening supply. -/
def Transition (s : State n) (op : Op n) (t : State n) : Prop :=
  match op.action with
  | .registerOnce =>
    s.policy op.asset = .absent ∧ s.supply op.asset = 0 ∧ t.policy op.asset = .once
  | .transfer _ _ q | .burn _ q =>
    s.policy op.asset ≠ .absent ∧ 0 < q ∧ t.policy op.asset = s.policy op.asset
  | .mint _ q =>
    0 < q ∧ ((s.policy op.asset = .once ∧ t.policy op.asset = .closed) ∨
      (s.policy op.asset = .unlimited ∧ t.policy op.asset = .unlimited))

structure Change (auth : Admit n) (s : State n) (op : Op n) (t : State n) : Prop where
  grant : auth s op = true
  policy : Transition s op t
  balance : ∀ i, debit i op.action ≤ s.balance op.asset i ∧
    t.balance op.asset i + debit i op.action = s.balance op.asset i + credit i op.action
  supply : destroyed op.action ≤ s.supply op.asset ∧
    t.supply op.asset + destroyed op.action = s.supply op.asset + issued op.action
  frame : ∀ a, a ≠ op.asset →
    t.policy a = s.policy a ∧ t.supply a = s.supply a ∧ t.balance a = s.balance a

private theorem transition_iff :
    Transition s op t ↔ FundingAdmission.terms s op = true ∧
      t.policy op.asset = Ledger.nextPolicy (s.policy op.asset) op.action := by
  cases op with
  | mk a action =>
    cases action <;> cases h : s.policy a <;>
      simp [Transition,FundingAdmission.terms,Ledger.nextPolicy,h]

/-- Cancellation in the additive equations determines the closing state
    independently of how the host computes its admission decision. -/
theorem Change.unique {other : Admit n} (one : Change auth s op t)
    (two : Change other s op u) : t = u := by
  have same (a : Asset) :
      t.policy a = u.policy a ∧ t.supply a = u.supply a ∧ t.balance a = u.balance a := by
    by_cases hit : a = op.asset
    · subst a
      have policy := (transition_iff.mp one.policy).2.trans
        (transition_iff.mp two.policy).2.symm
      exact ⟨policy,Nat.add_right_cancel (one.supply.2.trans two.supply.2.symm),
        funext fun i => Nat.add_right_cancel ((one.balance i).2.trans (two.balance i).2.symm)⟩
    · obtain ⟨p,q,b⟩ := one.frame a hit
      obtain ⟨p',q',b'⟩ := two.frame a hit
      exact ⟨p.trans p'.symm,q.trans q'.symm,b.trans b'.symm⟩
  cases t
  cases u
  rw [State.mk.injEq]
  exact ⟨funext fun a => (same a).1,funext fun a => (same a).2.1,funext fun a => (same a).2.2⟩

theorem Change.funded (h : Change auth s op t) : FundingLedger.Funded s [op] := by
  intro cell
  rw [FundingLedger.required,FundingLedger.single]
  cases cell with
  | balance a i =>
    by_cases hit : a = op.asset
    · subst a
      simpa [FundingLedger.change,FundingLedger.amount] using (h.balance i).1
    · simp [FundingLedger.change,hit,FundingPlan.empty]
  | supply a =>
    by_cases hit : a = op.asset
    · subst a
      simpa [FundingLedger.change,FundingLedger.amount] using h.supply.1
    · simp [FundingLedger.change,hit,FundingPlan.empty]

private theorem of_step (ok : step auth s op = some t) : Change auth s op t := by
  obtain ⟨funded,grant,terms,post⟩ := FundingAdmission.step_iff.mp ok
  obtain ⟨_,balance,supply⟩ := Ledger.exact_step ok
  refine ⟨grant,transition_iff.mpr ⟨terms,?_⟩,balance,⟨?_,supply⟩,Ledger.frame ok⟩
  · rw [post]
    simp [FundingLedger.book,FundingLedger.advance]
  · simpa [FundingLedger.required,FundingLedger.single,FundingLedger.change,
      FundingLedger.amount] using funded (.supply op.asset)

theorem step_iff : Change auth s op t ↔ step auth s op = some t := by
  refine ⟨fun h => ?_,of_step⟩
  have ok : step auth s op = some (FundingLedger.book s [op]) :=
    FundingAdmission.step_iff.mpr ⟨h.funded,h.grant,(transition_iff.mp h.policy).1,rfl⟩
  rw [h.unique (of_step ok)]
  exact ok

theorem Change.preserves (h : Change auth s op t) (hs : Backed s) : Backed t :=
  Ledger.preserves (step_iff.mp h) hs

/-- A self-transfer has zero net effect, but its full debit must be funded
    before credit and its quantity must be positive. -/
theorem self_transfer {a : Asset} {i : Fin n} {q : Nat} :
    Change auth s ⟨a,.transfer i i q⟩ t ↔
    auth s ⟨a,.transfer i i q⟩ = true ∧ s.policy a ≠ .absent ∧
      0 < q ∧ q ≤ s.balance a i ∧ t = s := by
  have unchanged (grant : auth s ⟨a,.transfer i i q⟩ = true)
      (live : s.policy a ≠ .absent) (pos : 0 < q) (enough : q ≤ s.balance a i) :
      Change auth s ⟨a,.transfer i i q⟩ s := by
    refine ⟨grant,⟨live,pos,rfl⟩,fun j => ?_,⟨Nat.zero_le _,rfl⟩,fun _ _ => ⟨rfl,rfl,rfl⟩⟩
    by_cases same : j = i <;> simp [debit,credit,same,enough]
  constructor
  · intro h
    obtain ⟨live,pos,_⟩ := h.policy
    have enough : q ≤ s.balance a i := by simpa [debit] using (h.balance i).1
    exact ⟨h.grant,live,pos,enough,h.unique (unchanged h.grant live pos enough)⟩
  · rintro ⟨grant,live,pos,enough,rfl⟩
    exact unchanged grant live pos enough

structure At (auth : Admit n) (s : State n) (first : List (Op n)) (op : Op n)
    (last : List (Op n)) (t u v : State n) : Prop where
  before : run auth s first = some u
  change : Change auth u op v
  after : run auth v last = some t

private theorem append :
    run auth s (first ++ last) = (run auth s first).bind fun x => run auth x last := by
  induction first generalizing s with
  | nil => rfl
  | cons o first ih => simp [run,Option.bind_assoc,ih]

theorem run_iff :
    run auth s (first ++ op :: last) = some t ↔ ∃ u v, At auth s first op last t u v := by
  rw [append,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨u,before,tail⟩
    obtain ⟨v,h,after⟩ := Option.bind_eq_some_iff.mp tail
    exact ⟨u,v,before,step_iff.mpr h,after⟩
  · rintro ⟨u,v,h⟩
    exact ⟨u,h.before,Option.bind_eq_some_iff.mpr ⟨v,step_iff.mp h.change,h.after⟩⟩

theorem At.unique (one : At auth s first op last t u v)
    (two : At auth s first op last t u' v') : u = u' ∧ v = v' := by
  have same := Option.some.inj (one.before.symm.trans two.before)
  subst u'
  exact ⟨rfl,one.change.unique two.change⟩

private theorem backed (ok : run auth s ops = some t) (hs : Backed s) : Backed t := by
  have h := Ledger.batch_preserves auth ops hs
  rwa [commit,ok,Option.getD_some] at h

theorem At.preserves (h : At auth s first op last t u v) (hs : Backed s) :
    Backed u ∧ Backed v ∧ Backed t := by
  have early := backed h.before hs
  have later := h.change.preserves early
  exact ⟨early,later,backed h.after later⟩

theorem rollback (failed : run auth s ops = none) : commit auth s ops = s := by
  rw [commit,failed]
  rfl

/-- A prefix succeeds, but no closing state satisfies the exact change
    for the next instruction. Any suffix is immaterial to the refusal. -/
structure Blocked (auth : Admit n) (s : State n) (first : List (Op n))
    (op : Op n) (u : State n) : Prop where
  before : run auth s first = some u
  impossible : ∀ v, ¬ Change auth u op v

theorem Blocked.failed (h : Blocked auth s first op u) :
    run auth s (first ++ op :: last) = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro t ok
  obtain ⟨w,v,hit⟩ := run_iff.mp ok
  have same := Option.some.inj (hit.before.symm.trans h.before)
  subst w
  exact h.impossible v hit.change

theorem Blocked.rollback (h : Blocked auth s first op u) :
    commit auth s (first ++ op :: last) = s :=
  OperationDelta.rollback h.failed

theorem failed_iff :
    run auth s ops = none ↔ ∃ first op last u,
      ops = first ++ op :: last ∧ Blocked auth s first op u := by
  constructor
  · induction ops generalizing s with
    | nil => intro bad; contradiction
    | cons op rest ih =>
      rw [run]
      cases hit : step auth s op with
      | none =>
        intro _
        refine ⟨[],op,rest,s,rfl,rfl,?_⟩
        intro v h
        have yes := step_iff.mp h
        rw [hit] at yes
        contradiction
      | some u =>
        intro bad
        obtain ⟨first,denied,last,w,rfl,blocked⟩ := ih bad
        exact ⟨op :: first,denied,last,w,rfl,by rw [run,hit]; exact blocked.before,
          blocked.impossible⟩
  · rintro ⟨first,op,last,u,rfl,h⟩
    exact h.failed

private theorem frontier {pre extra tail : List (Op n)} (bad : Blocked auth s first op u)
    (good : run auth s pre = some v) (more : pre = first ++ extra)
    (rest : op :: last = extra ++ tail) : first = pre := by
  subst pre
  cases extra with
  | nil => rw [List.append_nil]
  | cons head more =>
    have same := (List.cons.inj rest).1
    subst head
    rw [bad.failed] at good
    contradiction

/-- A rejected batch identifies exactly one first failure and the state
    just before it, even if the same operation recurs elsewhere. -/
theorem Blocked.unique {pre post : List (Op n)} {other : Op n}
    (one : Blocked auth s first op u) (two : Blocked auth s pre other v)
    (same : first ++ op :: last = pre ++ other :: post) :
    first = pre ∧ op = other ∧ last = post ∧ u = v := by
  have position : first = pre := by
    rcases List.append_eq_append_iff.mp same with ⟨_,more,rest⟩ | ⟨_,more,rest⟩
    · exact frontier one two.before more rest
    · exact (frontier two one.before more rest).symm
  subst pre
  obtain ⟨eq,suffix⟩ := List.cons.inj (List.append_cancel_left same)
  exact ⟨rfl,eq,suffix,Option.some.inj (one.before.symm.trans two.before)⟩

end SoraSwap.OperationDelta
