/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorAdaptive

/-! Only proposed debit accounts on the first adaptive execution need
funds and policy agreement. No agreement is needed on unchosen branches,
other assets, supply, or balances of credit-only accounts. -/
namespace SoraSwap.CodeOperatorFunds
open CodeOperatorAdaptive (Policy Plan collect)
open CodeOperatorSession (Scope Same context within advance score offer accepted inputs)
open CodeOperatorHistory (Attempt)
open CodeOperatorCommit (commit proposal execute post save)
open CodeOperatorPrivacy (observe)
open CodeOperatorSelect (Registry)
open CodePolicy (Loaded)
open OperatorExecution (State Flow Call)
open OperatorExecution.Projection (move silent)
open Ledger (Op Admit Asset)

variable {n m : Nat} {d : Registry} {x : Loaded} {b : Scope m}

abbrev Payers (n : Nat) := Asset → Fin n → Prop

def Balances (pay : Payers n) (l r : Ledger.State n) :=
  ∀ coin who, pay coin who → (l.policy coin = .absent ↔ r.policy coin = .absent) ∧
    l.balance coin who = r.balance coin who

def allows (pay : Payers n) : Flow n → Prop
  | .none => True
  | .deposit coin src _ _ | .release coin src _ _ => pay coin src

def uses (file : CodeImage.File) (d : Registry) (pay : Payers n) (one : Policy n m) :
    State n m → (Fin m → Nat) → Plan n b → Prop
  | _,_,.done => True
  | s,h,.read ctx v next => uses file d pay one s h (next (CodeOperatorRead.ask file ctx s h v))
  | s,h,.write a _ next =>
    let w := context a (one s a)
    (∀ q, offer file d s w = some q → allows pay q.flow) ∧
      uses file d pay one (advance file d s w) (score file d s w h) (next (observe file d s w))

def Agreement (pay : Payers n) (l r : Ledger.State n) (grant other : Admit n) :=
  ∀ coin src dst q, pay coin src →
    grant l ⟨coin,.transfer src dst q⟩ = other r ⟨coin,.transfer src dst q⟩

def Compatible (pay : Payers n) (b : Scope m) (one two : Policy n m) :=
  ∀ s t : State n m, Same b s t → Balances pay s.ledger t.ledger →
    ∀ a, within b a → Agreement pay s.ledger t.ledger (one s a) (two t a)

variable {pay : Payers n} {l r : Ledger.State n} {s t : State n m}
  {a : Attempt n m} {grant other : Admit n} {file : CodeImage.File}

def Pair (pay : Payers n) (left right : Option (Ledger.State n)) :=
  left.isSome = right.isSome ∧
    ∀ u v, left = some u → right = some v → Balances pay u v

theorem transfer {coin : Asset} {src dst : Fin n} {q : Nat} (same : Balances pay l r)
    (auth : Agreement pay l r grant other) (funds : pay coin src) :
    let op : Op n := ⟨coin,.transfer src dst q⟩
    Pair pay (Ledger.step grant l op) (Ledger.step other r op) := by
  obtain ⟨present,cash⟩ := same coin src funds
  constructor
  · simp [Ledger.step,Ledger.allowed,auth coin src dst q funds,present,cash]
    split <;> rfl
  intro u v one two a i covered
  obtain ⟨registered,eq⟩ := same a i covered
  by_cases h : a = coin
  · subst a
    refine ⟨by rw [Ledger.transfer_policy one,Ledger.transfer_policy two,registered],?_⟩
    have left := ((Ledger.exact_step one).2.1 i).2
    have right := ((Ledger.exact_step two).2.1 i).2
    rw [eq] at left
    exact Nat.add_right_cancel (left.trans right.symm)
  · obtain ⟨lp,_,lb⟩ := Ledger.frame one a h
    obtain ⟨rp,_,rb⟩ := Ledger.frame two a h
    rw [lp,rp,lb,rb]
    exact ⟨registered,eq⟩

theorem moved (same : Balances pay l r) (auth : Agreement pay l r grant other)
    {f : Flow n} (covered : allows pay f) :
    Pair pay (move grant l f) (move other r f) := by
  cases f with
  | none => exact ⟨rfl,fun _ _ h k => by cases h; cases k; exact same⟩
  | release | deposit =>
    simp only [move]
    split
    · exact transfer same auth covered
    · exact ⟨rfl,by simp⟩

theorem parallel (same : Same b s t) (access : within b a)
    (cash : Balances pay s.ledger t.ledger)
    (auth : Agreement pay s.ledger t.ledger grant other)
    (scope : ∀ q, offer file d s (context a grant) = some q → allows pay q.flow) :
    accepted file d s (context a grant) = accepted file d t (context a other) ∧
    Balances pay (advance file d s (context a grant)).ledger
      (advance file d t (context a other)).ledger := by
  have eq := CodeOperatorSession.offers (file := file) (d := d)
    (grant := grant) (other := other) same access
  unfold accepted advance commit execute
  unfold offer at eq scope
  rw [← eq]
  cases e : proposal file d (context a grant).ctx s (context a grant).call with
  | none => exact ⟨rfl,cash⟩
  | some q =>
    obtain ⟨yes,next⟩ := moved cash auth (scope q e)
    simp only [Option.bind_some,post,context]
    cases left : move grant s.ledger q.flow <;> cases right : move other t.ledger q.flow <;>
      rw [left,right] at yes <;> try contradiction
    · exact ⟨rfl,cash⟩
    · have later := next _ _ left right
      cases a.call <;> cases e : q.change <;> simp only [Option.bind_some,save,e] <;>
        first | exact ⟨rfl,later⟩ | exact ⟨trivial,cash⟩

theorem equal {one two : Policy n m} (ok : CodeOperatorImage.Checked x)
    (same : Same b s t) (cash : Balances pay s.ledger t.ledger)
    (auth : Compatible pay b one two) (h : Fin m → Nat) (plan : Plan n b)
    (scope : uses x.file d pay one s h plan) :
    collect x.file d one s h plan = collect x.file d two t h plan := by
  induction plan generalizing s t h with
  | done => rfl
  | read f v next ih =>
    simp only [collect,← CodeOperatorAdaptive.visible ok same f h v]
    exact congrArg (List.cons _) (ih _ same cash h scope)
  | write a access next ih =>
    rw [uses] at scope
    obtain ⟨decision,later⟩ := parallel same access cash (auth s t same cash a access) scope.1
    have first : observe x.file d s (context a (one s a)) =
        observe x.file d t (context a (two t a)) :=
      (CodeOperatorPrivacy.admission (a := context a (one s a)) (b := context a (two t a))
        (d := d) (g := d) (s := s) (t := t) ok rfl (congrArg CodeOperatorPrivacy.mask
          (inputs same access))).mpr decision
    obtain ⟨step,eq⟩ := CodeOperatorSession.preserve same access decision
    simp only [collect,← first,← eq]
    exact congrArg (List.cons _) (ih _ step later _ scope.2)

end SoraSwap.CodeOperatorFunds
