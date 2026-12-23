/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginAdaptive

/-! Agreement is needed only on collateral registration, balances of possible
debit accounts and admission for those collateral transfers. -/
namespace SoraSwap.CodeMarginFunds
open CodeMarginAdaptive (Policy Plan collect)
open CodeMarginScope (Scope Same context masked within)
open CodeMarginSession (commit)
open CodeMarginHistory (Attempt permitted payment packet)
open CodeMarginCommit (proposal execute)
open CodeMarginPosting (post)
open CodeMarginMask (mask)
open CodeMarginPrivacy (observe source)
open CodePolicy (Loaded)
open MarginExecution (Config State)
open Ledger (Op Admit)

variable {n m : Nat} {d : CodeMarginCommit.Presence} {x : Loaded} {c : Config n} {b : Scope m}

structure Balances (coin : Ledger.Asset) (payer : Fin n → Prop) (l r : Ledger.State n) : Prop where
  registered : l.policy coin = .absent ↔ r.policy coin = .absent
  funds : ∀ who, payer who → l.balance coin who = r.balance coin who

def allowed (payer : Fin n → Prop) (a : Attempt n m) :=
  match a.method with
  | .account (.deposit _) => payer a.actor
  | _ => True

def uses (payer : Fin n → Prop) : Plan n b → Prop
  | .done => True
  | .read _ _ next => ∀ data, uses payer (next data)
  | .write a _ next => allowed payer a ∧ ∀ row, uses payer (next row)

def Agreement (c : Config n) (payer : Fin n → Prop) (l r : Ledger.State n) (grant other : Admit n) :=
  ∀ src dst q, payer src → grant l ⟨c.asset,.transfer src dst q⟩ = other r ⟨c.asset,.transfer src dst q⟩

def Compatible (c : Config n) (payer : Fin n → Prop) (b : Scope m) (grant other : Policy n m) :=
  ∀ s t : State n m, Same b s t → Balances c.asset payer s.ledger t.ledger →
    ∀ a, within b a → allowed payer a → Agreement c payer s.ledger t.ledger (grant s a) (other t a)

variable {payer : Fin n → Prop} {l r : Ledger.State n} {s t : State n m}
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

theorem charges (ok : CodeMarginImage.Checked x)
    (same : Same b s t) (access : within b a) :
    CodeMarginPublic.effects (proposal x.file d c s (context a grant)) =
      CodeMarginPublic.effects (proposal x.file d c t (context a other)) := by
  simp only [proposal,CodeMarginRuntime.planned ok]
  have agree := masked (c := c) (grant := grant) (other := other) same access
    d.configured d.stored d.explicit
  have eq := congrArg (fun f => CodeMarginPublic.effects (CodeMarginExecution.dry f)) agree
  simp only [CodeMarginMask.planned] at eq
  change CodeMarginPublic.effects (if a.granted (CodeMarginHistory.role a.method) then _ else none) =
    CodeMarginPublic.effects (if a.granted (CodeMarginHistory.role a.method) then _ else none)
  split
  · exact eq
  · rfl

theorem paymentSource (custody : payer c.vault) (funds : allowed payer a)
    {p : CodeMarginExecution.Proposal n} (got : CodeMarginPosting.planned c s a = some p) :
    (∀ r, p.change ≠ .register r) ∧
      (p.ops = [] ∨ ∃ src dst q, payer src ∧ p.ops = [⟨c.asset,.transfer src dst q⟩]) := by
  obtain ⟨_,ops,effect⟩ := CodeMarginPosting.effects _ _ _ got
  cases kind : a.method with
  | penalty q =>
    simp only [kind] at effect
    simp [effect.1,ops,packet,kind]
  | account call =>
    simp only [kind] at effect
    obtain ⟨u,prep,change,_⟩ := effect
    refine ⟨by simp [change],?_⟩
    simp only [ops,packet,kind,prep,Option.map_some,Option.getD_some,payment]
    split
    · rename_i pos
      right
      refine ⟨_,_,_,?_,rfl⟩
      cases call <;> simp only [MarginExecution.Projection.prepare] at prep
      case deposit =>
        split at prep <;> try contradiction
        cases prep
        simpa [allowed,kind] using funds
      all_goals
        obtain ⟨z,_,prep⟩ := Option.bind_eq_some_iff.mp prep
        split at prep <;> try contradiction
        cases prep
        first | exact custody | (change 0 < 0 at pos; omega)
    · exact .inl rfl

theorem posted {p : CodeMarginExecution.Proposal n} {l : Ledger.State n}
    (good : ∀ r, p.change ≠ .register r) (ran : Ledger.run a.auth s.ledger p.ops = some l) :
    ∃ t, post s a p = some t ∧ t.ledger = l := by
  rw [post,ran,Option.bind_some]
  cases h : p.change with
  | register r => exact (good r h).elim
  | _ => exact ⟨_,rfl,rfl⟩

theorem parallel (ok : CodeMarginImage.Checked x) (same : Same b s t)
    (access : within b a) (custody : payer c.vault) (funds : allowed payer a)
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
  have ops : p.ops = q.ops := congrArg Prod.fst (Option.some.inj eq)
  rw [CodeMarginCommit.proposed ok] at one two
  obtain ⟨valid,pay⟩ := paymentSource (a := context a grant) custody funds one
  have second := (paymentSource (a := context a other) custody funds two).1
  have pair :
      (Ledger.run grant s.ledger p.ops).isSome = (Ledger.run other t.ledger p.ops).isSome ∧
      ∀ u v, Ledger.run grant s.ledger p.ops = some u →
        Ledger.run other t.ledger p.ops = some v → Balances c.asset payer u v := by
    rcases pay with silent|⟨src,dst,z,paid,h⟩
    · rw [silent]
      exact ⟨rfl,fun _ _ h k => by cases h; cases k; exact cash⟩
    · rw [h]
      exact transfer cash auth paid
  simp only [Option.bind_some]
  obtain ⟨yes,next⟩ := pair
  rw [ops] at yes
  cases left : Ledger.run grant s.ledger p.ops <;>
    cases right : Ledger.run other t.ledger q.ops <;>
    rw [ops] at left <;> rw [left,right] at yes <;> try contradiction
  · rw [← ops] at left
    simp only [post,context,left,right,Option.bind_none,Option.getD_none]
    exact ⟨trivial,cash⟩
  · rw [← ops] at left
    obtain ⟨u,one,lu⟩ := posted (a := context a grant) valid left
    obtain ⟨v,two,lv⟩ := posted (a := context a other) second right
    rw [one,two,Option.getD_some,Option.getD_some,lu,lv]
    exact ⟨rfl,next _ _ left (ops.symm ▸ right)⟩

theorem equal {one two : Policy n m} (ok : CodeMarginImage.Checked x)
    (same : Same b s t) (custody : payer c.vault)
    (cash : Balances c.asset payer s.ledger t.ledger)
    (auth : Compatible c payer b one two) (plan : Plan n b) (scope : uses payer plan) :
    collect x.file d c one s plan = collect x.file d c two t plan := by
  induction plan generalizing s t with
  | done => rfl
  | read f v next ih =>
    simp only [collect,CodeMarginAdaptive.visible (cfg := c) ok same f v]
    exact congrArg (List.cons _) (ih _ same cash (scope _))
  | write a access next ih =>
    obtain ⟨decision,later⟩ := parallel (d := d) ok same access custody scope.1 cash
      (auth s t same cash a access scope.1)
    have first : observe x.file d c s (context a (one s a)) =
        observe x.file d c t (context a (two t a)) :=
      (CodeMarginPrivacy.admission (a := context a (one s a)) (b := context a (two t a))
        (d := d) (g := d) (c := c) (v := c) (s := s) (t := t) ok rfl (masked same access _ _ _)).mpr decision
    have step := CodeMarginSession.preserve (a := a) (d := d) (c := c)
      (grant := one s a) (other := two t a) ok same decision
    simp only [collect,first]
    exact congrArg (List.cons _) (ih _ step later (scope.2 _))

end SoraSwap.CodeMarginFunds
