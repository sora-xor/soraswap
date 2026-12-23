/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEscrowAdaptive

/-!
Transfers check registration and the source balance. They never require
matching recipient balances. Scope payers to custody and the callers
allowed to fund new IDs. Use a separate condition on host admission.
-/
namespace SoraSwap.CodeEscrowFunds
open CodeEscrowSession (context within Same Scope masked)
open CodeEscrowPrivacy (mask)
open CodeEscrowCommit (proposal execute commit effect)
open CodeEscrowPlan (plan)
open CodeEscrowReceipt (effects)
open CodeEscrowDecode (Proposal)
open CodeEscrowAdaptive (Policy)
open CodePolicy (Loaded)
open Escrow (Config State)
open EscrowExecution (Context Call)
open Ledger (Op Asset Admit)

variable {n : Nat}

structure Balances (payer : Fin n → Prop) (l r : Ledger.State n) : Prop where
  registered : ∀ coin, l.policy coin = .absent ↔ r.policy coin = .absent
  funds : ∀ coin who, payer who → l.balance coin who = r.balance coin who

def allowed (payer : Fin n → Prop) (ctx : Context n) : Call n → Prop
  | .openEscrow .. => payer ctx.actor
  | _ => True

def Charge (payer : Fin n → Prop) (o : Option (Op n)) :=
  ∀ a ∈ o.toList, ∃ coin src dst q, a = ⟨coin,.transfer src dst q⟩ ∧ payer src

variable {payer : Fin n → Prop} {x : Loaded} {c : Config n} {s t : State n} {i : Nat}
  {grant other : Admit n} {ctx : Context n} {op : Call n} {b : Scope}

private theorem erase {u v : Option (Proposal n)} (eq : effects u = effects v) :
    u.map (·.op) = v.map (·.op) := by
  cases u <;> cases v <;> simp [effects] at eq ⊢
  rename_i a d
  cases l : a.op <;> cases r : d.op <;> simp [l,r] at eq ⊢
  exact eq.1

def charge (file : CodeImage.File) (c : Config n) (ctx : Context n) (s : State n)
    (i : Nat) (op : Call n) := (proposal file c ctx s i op).map (·.op)

theorem same_charge (ok : CodeEscrowImage.Checked x) (same : Same b s t)
    (access : within b ctx i op) :
    charge x.file c (context ctx grant) s i op = charge x.file c (context ctx other) t i op := by
  have low := masked (c := c) (grant := grant) (other := other) same access
  rw [charge,charge,CodeEscrowCommit.proposed ok,CodeEscrowCommit.proposed ok]
  cases left : CodeEscrowSelect.input c (context ctx grant) s i op <;>
    cases right : CodeEscrowSelect.input c (context ctx other) t i op <;>
      simp only [CodeEscrowCommit.authorized,left,right,Option.map_none,Option.map_some,
        Option.bind_none,Option.bind_some,Option.some.injEq] at low ⊢
  · rfl
  · contradiction
  · contradiction
  rename_i f h
  have key : f.subject = h.subject := congrArg (·.subject) low
  have eq : effects (plan f) = effects (plan h) := by
    rw [← CodeEscrowPrivacy.planned f,← CodeEscrowPrivacy.planned h,low]
  by_cases yes : ctx.assetOps = true <;> by_cases hit : h.subject = i <;>
    simp [context,key,yes,hit,erase eq]

theorem sources {o : Option (Op n)} (ok : CodeEscrowImage.Checked x)
    (custody : payer c.custody) (funds : allowed payer ctx op)
    (yes : charge x.file c (context ctx grant) s i op = some o) : Charge payer o := by
  obtain ⟨p,read,rfl⟩ := Option.map_eq_some_iff.mp yes
  rw [CodeEscrowCommit.proposed ok] at read
  split at read
  case isFalse => contradiction
  obtain ⟨f,got,pre⟩ := Option.bind_eq_some_iff.mp read
  split at pre
  case isFalse => contradiction
  cases op <;> simp [CodeEscrowSelect.input] at got
  all_goals subst f
  case' trigger => cases row : s.book (ctx.eventId.getD 0) <;> cases evt : ctx.eventCode
  all_goals cases hit : s.book i
  all_goals
    simp [CodeEscrowSelect.base,context,plan,CodeEscrowPlan.opening,CodeEscrowPlan.take,
      CodeEscrowPlan.cancel,CodeEscrowPlan.refund,CodeEscrowPlan.release, *] at pre
  all_goals repeat' first | contradiction | rw [Option.bind_eq_some_iff] at pre |
    (obtain ⟨_,pre⟩ := pre) | split at pre
  all_goals try cases pre
  all_goals try subst p
  all_goals simp [Charge,CodeEscrowDecode.closing]
  all_goals first | exact ⟨_,_,⟨rfl,rfl⟩,custody⟩ | exact ⟨_,_,⟨rfl,rfl⟩,funds⟩

variable {l r u v : Ledger.State n}

theorem transfer {coin : Asset} {src dst : Fin n} {q : Nat}
    (same : Balances payer l r)
    (one : Ledger.step grant l ⟨coin,.transfer src dst q⟩ = some u)
    (two : Ledger.step other r ⟨coin,.transfer src dst q⟩ = some v) : Balances payer u v := by
  constructor
  · intro a
    by_cases equal : a = coin
    · subst a
      rw [Ledger.transfer_policy one,Ledger.transfer_policy two,same.registered]
    rw [(Ledger.frame one a equal).1,(Ledger.frame two a equal).1,same.registered]
  · intro a who permitted
    by_cases equal : a = coin
    · subst a
      have left := ((Ledger.exact_step one).2.1 who).2
      have right := ((Ledger.exact_step two).2.1 who).2
      rw [same.funds coin who permitted] at left
      exact Nat.add_right_cancel (left.trans right.symm)
    rw [(Ledger.frame one a equal).2.2,(Ledger.frame two a equal).2.2,same.funds a who permitted]

theorem parallel {o : Option (Op n)} (same : Balances payer l r)
    (auth : ∀ coin src dst q,
      grant l ⟨coin,.transfer src dst q⟩ = other r ⟨coin,.transfer src dst q⟩) (proof : Charge payer o) :
    (effect grant l o).isSome = (effect other r o).isSome ∧
      ∀ u v, effect grant l o = some u → effect other r o = some v → Balances payer u v := by
  cases o with
  | none =>
    refine ⟨rfl,?_⟩
    intro u v one two
    cases one
    cases two
    exact same
  | some a =>
    obtain ⟨coin,src,dst,q,rfl,funds⟩ := proof a (by simp)
    refine ⟨?_,fun _ _ one two => transfer same one two⟩
    simp [effect,Ledger.step,Ledger.allowed,auth,same.registered coin,same.funds coin src funds]
    split <;> rfl

theorem consistent (ok : CodeEscrowImage.Checked x)
    (records : Same b s t) (access : within b ctx i op)
    (custody : payer c.custody) (funds : allowed payer ctx op)
    (same : Balances payer s.ledger t.ledger)
    (auth : ∀ coin src dst q,
      grant s.ledger ⟨coin,.transfer src dst q⟩ = other t.ledger ⟨coin,.transfer src dst q⟩) :
    (execute x.file c (context ctx grant) s i op).isSome =
      (execute x.file c (context ctx other) t i op).isSome ∧
    Balances payer (commit x.file c (context ctx grant) s i op).ledger
      (commit x.file c (context ctx other) t i op).ledger := by
  have eq := same_charge (c := c) (grant := grant) (other := other) ok records access
  cases left : proposal x.file c (context ctx grant) s i op <;>
    cases right : proposal x.file c (context ctx other) t i op <;>
    simp only [charge,left,right,Option.map_some,Option.map_none,Option.some.injEq] at eq
  · simpa [commit,execute,left,right] using same
  · contradiction
  · contradiction
  rename_i p q
  have proof := sources (o := p.op) (i := i) (s := s) (grant := grant) ok custody funds
    (by simp [charge,left])
  obtain ⟨bits,after⟩ := parallel same auth proof
  simp only [commit,execute,left,right,Option.bind_some,CodeEscrowCommit.post,← eq]
  simp only [context]
  cases one : effect grant s.ledger p.op <;> cases two : effect other t.ledger p.op <;>
    simp only [one,two,Option.map_none,Option.map_some,Option.getD_some,Option.getD_none] at bits ⊢
  · exact ⟨True.intro,same⟩
  · cases bits
  · cases bits
  · exact ⟨rfl,after _ _ one two⟩

theorem supply (ok : CodeEscrowImage.Checked x) :
    (commit x.file c (context ctx grant) s i op).ledger.supply = s.ledger.supply := by
  cases h : execute x.file c (context ctx grant) s i op with
  | none => simp [commit,h]
  | some out =>
    simp only [commit,h,Option.map_some,Option.getD_some]
    obtain ⟨_,_,p,_,_,_,yes,ran,_⟩ := CodeEscrowCommit.applied h
    have proved := sources (payer := fun _ => True) (o := p.op) (ctx := ctx) (c := c)
      (i := i) (s := s) (grant := grant) (op := op) ok trivial (by cases op <;> trivial)
      (by simp [charge,yes])
    cases packet : p.op with
    | none =>
      rw [packet,effect,Option.some.injEq] at ran
      rw [ran]
    | some a =>
      obtain ⟨coin,src,dst,q,rfl,_⟩ := proved a (by simp [packet])
      rw [packet,effect] at ran
      funext k
      by_cases eq : k = coin
      · subst k
        exact (Ledger.exact_step ran).2.2
      exact (Ledger.frame ran k eq).2.1

end SoraSwap.CodeEscrowFunds
