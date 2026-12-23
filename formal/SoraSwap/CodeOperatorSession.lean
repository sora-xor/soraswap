/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorPrivacy
import SoraSwap.CodeOperatorHealth

/-! Writers can access selected service records. The remaining records
need only agree on their two public projections. Calls may use different
ledger policies. A common decision preserves the relation. -/
namespace SoraSwap.CodeOperatorSession
open CodeOperatorHistory (Attempt)
open CodeOperatorRead (state unbond visible View)
open CodeOperatorSelect (Registry input)
open CodeOperatorPrivacy (mask)
open CodeOperatorCommit (execute proposal commit save)
open OperatorExecution (State Call Result Service)
open OperatorExecution.Projection (put)
open CodeOperatorExecution (Proposal)

variable {n m : Nat}

abbrev Scope (m : Nat) := Fin m → Prop

def within (b : Scope m) (a : Attempt n m) :=
  match a.call with
  | .setDelay _ => True
  | .act i _ | .register i _ => b i

structure Same (b : Scope m) (s t : State n m) : Prop where
  delay : s.delay = t.delay
  records : ∀ i, b i → s.book i = t.book i
  summary : ∀ i h, state (s.book i) h = state (t.book i) h
  release : ∀ i d, unbond (s.book i) d = unbond (t.book i) d

def context (a : Attempt n m) (auth : Ledger.Admit n) :=
  {a with ctx := {a.ctx with auth}}

def offer (file : CodeImage.File) (d : Registry) (s : State n m) (a : Attempt n m) :=
  proposal file d a.ctx s a.call

def accepted (file : CodeImage.File) (d : Registry) (s : State n m) (a : Attempt n m) :=
  (execute file d a.ctx s a.call).isSome

def advance (file : CodeImage.File) (d : Registry) (s : State n m) (a : Attempt n m) :=
  (commit file d a.ctx s a.call).state

def score (file : CodeImage.File) (d : Registry) (s : State n m) (a : Attempt n m)
    (h : Fin m → Nat) :=
  if accepted file d s a then
    CodeOperatorHealth.record h a.call ((offer file d s a).bind (·.health))
  else h

variable {b : Scope m} {s t : State n m} {a : Attempt n m}
  {d : Registry} {file : CodeImage.File} {grant other : Ledger.Admit n}

theorem view (same : Same b s t) (h : Fin m → Nat) (v : View m) :
    visible s h v = visible t h v := by
  cases v with
  | main => rfl
  | state => exact same.summary ..
  | unbond => simp only [visible,same.delay,same.release]

theorem inputs (same : Same b s t) (access : within b a) :
    input d (context a grant).ctx s a.call = input d (context a other).ctx t a.call := by
  cases e : a.call with
  | setDelay =>
    simp only [input,context,same.delay,CodeOperatorSelect.base]
  | register i terms =>
    simp only [within,e] at access
    simp only [input,context,same.delay,same.records i access,CodeOperatorSelect.base]
  | act i task =>
    simp only [within,e] at access
    cases task <;> simp only [input,context,same.delay,same.records i access,
      CodeOperatorSelect.active,CodeOperatorSelect.base]

theorem offers (same : Same b s t) (access : within b a) :
    offer file d s (context a grant) = offer file d t (context a other) := by
  unfold offer proposal
  rw [show (context a grant).call = a.call by rfl,inputs (other := other) same access]
  rfl

theorem replaced (same : Same b s t) (l r : Ledger.State n) (i : Fin m) (row : Service n) :
    Same b {s with ledger := l,book := put s i row} {t with ledger := r,book := put t i row} := by
  refine ⟨same.delay,?_,?_,?_⟩
  · intro j access
    simp only [put,same.records j access]
  · intro j h
    by_cases eq : j = i <;> simp [put,eq,same.summary]
  · intro j d
    by_cases eq : j = i <;> simp [put,eq,same.release]

theorem saved (same : Same b s t) {l r : Ledger.State n} {call : Call n m} {p : Proposal n}
    {u v : Result n m} (left : save s call p l = some u) (right : save t call p r = some v) :
    Same b u.state v.state := by
  cases call <;> cases e : p.change <;> simp only [save,e] at left right <;> try contradiction
  all_goals cases left; cases right
  · exact replaced same ..
  · exact ⟨rfl,same.records,same.summary,same.release⟩
  · exact replaced same ..

theorem preserve (same : Same b s t) (access : within b a)
    (decision : accepted file d s (context a grant) = accepted file d t (context a other)) :
    Same b (advance file d s (context a grant)) (advance file d t (context a other)) ∧
      score file d s (context a grant) = score file d t (context a other) := by
  have common := offers (file := file) (d := d) (grant := grant) (other := other) same access
  refine ⟨?_,by funext h; rw [score,score,decision,common]; rfl⟩
  unfold accepted at decision
  unfold advance commit
  cases left : execute file d (context a grant).ctx s (context a grant).call <;>
    cases right : execute file d (context a other).ctx t (context a other).call <;>
    rw [left,right] at decision <;> try contradiction
  · exact same
  · obtain ⟨p,hp,done⟩ := Option.bind_eq_some_iff.mp left
    obtain ⟨q,hq,done'⟩ := Option.bind_eq_some_iff.mp right
    unfold offer at common
    rw [hp,hq] at common
    cases Option.some.inj common
    obtain ⟨_,_,saved₁⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨_,_,saved₂⟩ := Option.bind_eq_some_iff.mp done'
    exact saved same saved₁ saved₂

end SoraSwap.CodeOperatorSession
