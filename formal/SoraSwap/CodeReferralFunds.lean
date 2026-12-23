/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeReferralAdaptive

/-! Agreement is needed only on reward registration, balances of possible
debit accounts and admission for those reward transfers. -/
namespace SoraSwap.CodeReferralFunds
open CodeReferralAdaptive (Policy Plan collect)
open CodeReferralSession (Scope Same context masked within)
open CodeReferralHistory (Attempt permitted payment line)
open CodeReferralCommit (commit proposal execute post)
open CodeReferralPrivacy (observe mask)
open CodePolicy (Loaded)
open ReferralExecution (Config Registry)
open Ledger (Op Admit)

variable {n m : Nat} {d : Option Nat} {x : Loaded} {c : Config n} {b : Scope m}

structure Balances (coin : Ledger.Asset) (payer : Fin n → Prop) (l r : Ledger.State n) : Prop where
  registered : l.policy coin = .absent ↔ r.policy coin = .absent
  funds : ∀ who, payer who → l.balance coin who = r.balance coin who

def allowed (payer : Fin n → Prop) (a : Attempt n m) :=
  match a.call with
  | .accrue .. => payer a.actor
  | _ => True

def uses (payer : Fin n → Prop) : Plan n b → Prop
  | .done => True
  | .read _ _ next => ∀ data, uses payer (next data)
  | .write a _ next => allowed payer a ∧ ∀ row, uses payer (next row)

def Agreement (c : Config n) (payer : Fin n → Prop) (l r : Ledger.State n) (grant other : Admit n) :=
  ∀ src dst q, payer src → grant l ⟨c.asset,.transfer src dst q⟩ = other r ⟨c.asset,.transfer src dst q⟩

def Compatible (c : Config n) (payer : Fin n → Prop) (b : Scope m) (grant other : Policy n m) :=
  ∀ s t : Registry n m, Same b s.book t.book → Balances c.asset payer s.ledger t.ledger →
    ∀ a, within b a → allowed payer a → Agreement c payer s.ledger t.ledger (grant s a) (other t a)

variable {payer : Fin n → Prop} {l r : Ledger.State n} {s t : Registry n m}
  {a : Attempt n m} {grant other : Admit n}

theorem transfer {src dst : Fin n} {q : Nat} (same : Balances c.asset payer l r)
    (auth : Agreement c payer l r grant other) (funds : payer src) :
    let op : Op n := ⟨c.asset,.transfer src dst q⟩
    (Ledger.run grant l [op]).isSome = (Ledger.run other r [op]).isSome ∧
      ∀ u v, Ledger.run grant l [op] = some u → Ledger.run other r [op] = some v →
        Balances c.asset payer u v := by
  dsimp
  simp [Ledger.run]
  constructor
  · simp [Ledger.step,Ledger.allowed,auth src dst q funds,same.registered,same.funds src funds]
    split <;> rfl
  intro u v one two
  constructor
  · rw [Ledger.transfer_policy one,Ledger.transfer_policy two,same.registered]
  · intro who paid
    have left := ((Ledger.exact_step one).2.1 who).2
    have right := ((Ledger.exact_step two).2.1 who).2
    rw [same.funds who paid] at left
    exact Nat.add_right_cancel (left.trans right.symm)

theorem charges (ok : CodeReferralImage.Checked x)
    (same : Same b s.book t.book) (access : within b a) :
    CodeReferralReceipt.effects (proposal x.file d c s (context a grant)) =
      CodeReferralReceipt.effects (proposal x.file d c t (context a other)) := by
  rw [CodeReferralCommit.proposed ok,CodeReferralCommit.proposed ok,
    CodeReferralSession.role,CodeReferralSession.role]
  split
  · rw [← CodeReferralPrivacy.planned,← CodeReferralPrivacy.planned (CodeReferralSelect.input d c
      t.book (context a other)),masked same access]
  · rfl

theorem parallel (ok : CodeReferralImage.Checked x) (same : Same b s.book t.book)
    (access : within b a) (custody : payer c.treasury) (funds : allowed payer a)
    (cash : Balances c.asset payer s.ledger t.ledger)
    (auth : Agreement c payer s.ledger t.ledger grant other) :
    (execute x.file d c s (context a grant)).isSome = (execute x.file d c t (context a other)).isSome ∧
    Balances c.asset payer (commit x.file d c s (context a grant)).ledger
      (commit x.file d c t (context a other)).ledger := by
  have eq := charges (d := d) (c := c) (grant := grant) (other := other) ok same access
  unfold commit execute
  cases one : proposal x.file d c s (context a grant) <;>
    cases two : proposal x.file d c t (context a other) <;>
    rw [one,two] at eq <;> try contradiction
  · exact ⟨rfl,cash⟩
  rename_i p q
  have ops : p.op.toList = q.op.toList := Option.some.inj eq
  have pair :
      (Ledger.run grant s.ledger p.op.toList).isSome = (Ledger.run other t.ledger p.op.toList).isSome ∧
      ∀ u v, Ledger.run grant s.ledger p.op.toList = some u →
        Ledger.run other t.ledger p.op.toList = some v → Balances c.asset payer u v := by
    rw [CodeReferralCommit.effects ok one]
    cases kind : a.call with
    | bind =>
      simp only [payment,line,context,kind,Ledger.run,Option.some.injEq]
      exact ⟨rfl,fun _ _ h k => by cases h; cases k; exact cash⟩
    | accrue =>
      simp only [allowed,kind] at funds
      simp only [payment,line,context,kind]
      exact transfer cash auth funds
    | claim =>
      simp only [payment,line,context,kind]
      exact transfer cash auth custody
  simp only [Option.bind_some,post,← ops,context]
  obtain ⟨yes,next⟩ := pair
  cases left : Ledger.run grant s.ledger p.op.toList <;>
    cases right : Ledger.run other t.ledger p.op.toList <;> rw [left,right] at yes <;> try contradiction
  · exact ⟨rfl,cash⟩
  · exact ⟨rfl,next _ _ left right⟩

theorem equal {one two : Policy n m} (ok : CodeReferralImage.Checked x)
    (same : Same b s.book t.book) (custody : payer c.treasury)
    (cash : Balances c.asset payer s.ledger t.ledger)
    (auth : Compatible c payer b one two) (plan : Plan n b) (scope : uses payer plan) :
    collect x.file d c one s plan = collect x.file d c two t plan := by
  induction plan generalizing s t with
  | done => rfl
  | read f v next ih =>
    simp only [collect,CodeReferralAdaptive.visible (cfg := c) ok same f v]
    exact congrArg (List.cons _) (ih _ same cash (scope _))
  | write a access next ih =>
    obtain ⟨decision,later⟩ := parallel (d := d) ok same access custody scope.1 cash
      (auth s t same cash a access scope.1)
    have first : observe x.file d c s (context a (one s a)) =
        observe x.file d c t (context a (two t a)) :=
      (CodeReferralPrivacy.admission (a := context a (one s a)) (b := context a (two t a))
        (d := d) (g := d) (c := c) (e := c) (s := s) (t := t) ok rfl (masked same access)).mpr decision
    have step := CodeReferralSession.preserve (a := a) (d := d) (c := c)
      (grant := one s a) (other := two t a) ok same decision
    simp only [collect,first]
    exact congrArg (List.cons _) (ih _ step later (scope.2 _))

end SoraSwap.CodeReferralFunds
