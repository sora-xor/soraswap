/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEscrowRead
import SoraSwap.CodeEscrowPrivacy

/-!
Public views, new deposits and exits have different access patterns.
A trigger may actually inspect a different ID from the journal key.
Scope the observation to the event ID, even for rejected calls.
-/
namespace SoraSwap.CodeEscrowSession
open CodeEscrowSelect (input base Frame stored)
open CodeEscrowPrivacy (mask)
open CodeEscrowCommit (execute commit)
open CodeEscrowRead (publicRow)
open EscrowExecution (Call Context)
open Escrow (Config State Row Offer)
open Ledger (Admit)
open CodePolicy (Loaded)

variable {n : Nat}

structure Scope where
  create : Nat → Prop
  finish : Nat → Prop
  view : Nat → Prop

def live (r : Row n) := (r.terms,r.result.isSome)

structure Same (b : Scope) (s t : State n) : Prop where
  occupied : ∀ i, b.create i → (s.book i).isSome = (t.book i).isSome
  terms : ∀ i, b.finish i → (s.book i).map live = (t.book i).map live
  visible : ∀ i, b.view i → publicRow (s.book i) = publicRow (t.book i)

def within (b : Scope) (ctx : Context n) (i : Nat) : Call n → Prop
  | .openEscrow .. => b.create i
  | .trigger => b.finish (ctx.eventId.getD 0)
  | .accept .. | .cancel | .refund => b.finish i
  | _ => True

def context (ctx : Context n) (grant : Admit n) := {ctx with auth := grant}

variable {x : Loaded} {b : Scope} {s t : State n} {ctx : Context n} {i : Nat}
  {op : Call n} {c : Config n} {grant other : Admit n}

private theorem shape {u v : Option (Row n)}
    (same : u.map live = v.map live) :
    u = none ∧ v = none ∨ ∃ o a d r q, u = some ⟨o,a,r⟩ ∧ v = some ⟨o,d,q⟩ ∧
      r.isSome = q.isSome := by
  cases u with
  | none => cases v <;> first | contradiction | exact .inl ⟨rfl,rfl⟩
  | some u =>
    cases v with
    | none => contradiction
    | some v =>
      obtain ⟨a,j,r⟩ := u
      obtain ⟨d,k,q⟩ := v
      simp [live] at same
      exact .inr ⟨a,j,k,r,q,rfl,by rw [same.1],same.2⟩

theorem masked (same : Same b s t) (access : within b ctx i op) :
    (input c (context ctx grant) s i op).map mask =
      (input c (context ctx other) t i op).map mask := by
  cases op with
  | openIntent | fill => rfl
  | openEscrow =>
    have occ := same.occupied i access
    cases left : s.book i <;> cases right : t.book i <;>
      simp [mask,input,base,context,left,right] at occ ⊢
  | trigger =>
    rcases shape (same.terms _ access) with ⟨left,right⟩ | ⟨o,a,d,r,q,left,right,eq⟩
    · simp [input,mask,base,context,left,right]
    cases r <;> cases q <;> simp [input,mask,base,context,left,right,stored] at eq ⊢
  | _ =>
    rcases shape (same.terms i access) with ⟨left,right⟩ | ⟨o,a,d,r,q,left,right,eq⟩
    · simp [input,mask,base,context,left,right]
    cases r <;> cases q <;> simp [input,mask,base,context,left,right,stored] at eq ⊢

def written (ctx : Context n) (s : State n) (i : Nat) : Call n → Option (Offer n × Option (Escrow.Receipt n))
  | .openEscrow a coin q expiry code =>
    some (⟨ctx.actor,coin,q,expiry.toNat,.escrow a code.toNat⟩,none)
  | .accept _ => (s.book i).map fun r =>
    (r.terms,some ⟨ctx.actor,ctx.slot,.accepted (stored r).2 false⟩)
  | .trigger => (s.book i).map fun r =>
    (r.terms,some ⟨ctx.actor,ctx.slot,.accepted (stored r).2 true⟩)
  | .cancel => (s.book i).map fun r => (r.terms,some ⟨ctx.actor,ctx.slot,.cancelled⟩)
  | .refund => (s.book i).map fun r => (r.terms,some ⟨ctx.actor,ctx.slot,.refunded⟩)
  | _ => none

def detail (r : Row n) := (r.terms,r.result)

theorem update {out : EscrowExecution.Result n} (ok : CodeEscrowImage.Checked x)
    (paid : execute x.file c (context ctx grant) s i op = some out) :
    (out.state.book i).map detail = written ctx s i op ∧
    (op = .trigger → ctx.eventId.getD 0 = i) ∧ ∀ j, j ≠ i → out.state.book j = s.book j := by
  obtain ⟨_,f,p,got,key,pre,_,_,post,_⟩ := CodeEscrowCommit.applied paid
  rw [post]
  simp only [Escrow.write,ite_true,Option.map_some]
  have trigger : op = .trigger → ctx.eventId.getD 0 = i := by
    rintro rfl
    simp only [input,Option.some.injEq] at got
    subst f
    exact key
  refine ⟨?_,trigger,fun j ne => by simp [ne]⟩
  rw [CodeEscrowPlan.proposed ok] at pre
  cases op <;> simp [input] at got
  all_goals subst f
  case' trigger => cases ev : ctx.eventCode
  all_goals
    simp [base,context,CodeEscrowPlan.plan,CodeEscrowPlan.opening,CodeEscrowPlan.take,
      CodeEscrowPlan.refund,CodeEscrowPlan.cancel,CodeEscrowPlan.release, *] at pre
  all_goals
    try rw [trigger rfl] at pre
  all_goals
    cases row : s.book i <;> simp [row,written] at pre ⊢
    all_goals repeat' first | contradiction | split at pre | (obtain ⟨_,pre⟩ := pre)
    all_goals first | rfl | (cases pre; rfl)

theorem matched (same : Same b s t) (access : within b ctx i op)
    (event : op = .trigger → ctx.eventId.getD 0 = i) :
    written ctx s i op = written ctx t i op := by
  cases op with
  | openEscrow | openIntent | fill => rfl
  | trigger =>
    rw [within,event rfl] at access
    rcases shape (same.terms i access) with ⟨left,right⟩ | ⟨o,a,d,r,q,left,right,_⟩ <;>
      simp [written,stored,left,right]
  | _ =>
    rcases shape (same.terms i access) with ⟨left,right⟩ | ⟨o,a,d,r,q,left,right,_⟩ <;>
      simp [written,stored,left,right]

private theorem visible {u v : Option (Row n)} (eq : u.map detail = v.map detail) :
    u.isSome = v.isSome ∧ u.map live = v.map live ∧ publicRow u = publicRow v := by
  cases u with
  | none => cases v <;> first | contradiction | exact ⟨rfl,rfl,rfl⟩
  | some u =>
    cases v with
    | none => contradiction
    | some v =>
      obtain ⟨a,j,r⟩ := u
      obtain ⟨d,k,q⟩ := v
      simp [detail] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨rfl,rfl,rfl⟩

theorem preserve (ok : CodeEscrowImage.Checked x) (same : Same b s t) (access : within b ctx i op)
    (bit : (execute x.file c (context ctx grant) s i op).isSome =
      (execute x.file c (context ctx other) t i op).isSome) :
    Same b (commit x.file c (context ctx grant) s i op)
      (commit x.file c (context ctx other) t i op) := by
  cases l : execute x.file c (context ctx grant) s i op <;>
    cases r : execute x.file c (context ctx other) t i op <;>
    simp only [commit,l,r,Option.map_none,Option.map_some,Option.getD_some,Option.getD_none] at bit ⊢
  · exact same
  · cases bit
  · cases bit
  · obtain ⟨new,event,left⟩ := update ok l
    obtain ⟨next,_,right⟩ := update ok r
    have eq := visible (new.trans ((matched same access event).trans next.symm))
    constructor
    · intro j allowed
      by_cases hit : j = i
      · subst j; exact eq.1
      rw [left j hit,right j hit,same.occupied j allowed]
    · intro j allowed
      by_cases hit : j = i
      · subst j; exact eq.2.1
      rw [left j hit,right j hit,same.terms j allowed]
    · intro j allowed
      by_cases hit : j = i
      · subst j; exact eq.2.2
      rw [left j hit,right j hit,same.visible j allowed]

end SoraSwap.CodeEscrowSession
