/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentRead
import SoraSwap.CodeIntentPrivacy

/-!
Scope public views to the published fields, new registrations to
presence, and closing attempts to the live offer and terminal bit.
Neither the original opening slot nor past solver identities are needed.
-/
namespace SoraSwap.CodeIntentSession
open CodeIntentSelect (Registry input base Frame stored cost)
open CodeIntentPrivacy (mask keep)
open CodeIntentCommit (execute commit)
open CodeIntentRead (publicRow)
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

def within (b : Scope) (_ctx : Context n) (i : Nat) : Call n → Prop
  | .openIntent .. => b.create i
  | .cancel | .fill _ => b.finish i
  | _ => True

def context (ctx : Context n) (grant : Admit n) := {ctx with auth := grant}

variable {x : Loaded} {m : Registry} {b : Scope} {s t : State n} {ctx : Context n} {i : Nat}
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
    (input m c (context ctx grant) s i op).map mask =
      (input m c (context ctx other) t i op).map mask := by
  cases op with
  | openIntent =>
    have occ := same.occupied i access
    cases left : s.book i <;> cases right : t.book i <;>
      simp [mask,input,base,context,keep,left,right] at occ ⊢
  | cancel | fill =>
    rcases shape (same.terms i access) with ⟨left,right⟩ | ⟨o,a,d,r,q,left,right,eq⟩
    · simp [input,mask,base,context,left,right]
    cases r <;> cases q <;> simp [input,mask,keep,base,context,left,right,stored] at eq ⊢
  | _ => rfl

def written (m : Registry) (ctx : Context n) (s : State n) (i : Nat) :
    Call n → Option (Offer n × Option (Escrow.Receipt n))
  | .openIntent a b q minimum bps expiry nonce =>
    some (⟨ctx.actor,a,q,expiry.toNat,.intent b minimum bps.toNat nonce.toNat⟩,none)
  | .cancel => (s.book i).map fun r => (r.terms,some ⟨ctx.actor,ctx.slot,.cancelled⟩)
  | .fill q => (s.book i).map fun r =>
    (r.terms,some ⟨ctx.actor,ctx.slot,.filled q (cost m r)⟩)
  | _ => none

def detail (r : Row n) := (r.terms,r.result)

theorem update {out : EscrowExecution.Result n} (ok : CodeIntentImage.Checked x)
    (paid : execute x.file m c (context ctx grant) s i op = some out) :
    (out.state.book i).map detail = written m ctx s i op ∧
    ∀ j, j ≠ i → out.state.book j = s.book j := by
  obtain ⟨_,_,f,p,got,_,pre,_,_,post,_⟩ := CodeIntentCommit.applied paid
  rw [post]
  simp only [Escrow.write,ite_true,Option.map_some]
  refine ⟨?_,fun j ne => by simp [ne]⟩
  rw [CodeIntentPlan.proposed ok] at pre
  cases op <;> simp [input] at got
  all_goals subst f
  all_goals
    simp only [base,context,CodeIntentPlan.plan,CodeIntentPlan.create,CodeIntentPlan.cancel,
      CodeIntentPlan.fill,CodeIntentExecution.opening,CodeIntentExecution.closing] at pre
    cases row : s.book i <;> simp [row,written] at pre ⊢
    all_goals repeat' first | contradiction | split at pre | (obtain ⟨_,pre⟩ := pre)
    all_goals first | rfl | (cases pre; rfl)

theorem matched (same : Same b s t) (access : within b ctx i op) :
    written m ctx s i op = written m ctx t i op := by
  cases op with
  | fill | cancel =>
    rcases shape (same.terms i access) with ⟨left,right⟩ | ⟨o,a,d,r,q,left,right,_⟩ <;>
      simp [written,cost,stored,left,right]
  | _ => rfl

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

theorem preserve (ok : CodeIntentImage.Checked x) (same : Same b s t) (access : within b ctx i op)
    (bit : (execute x.file m c (context ctx grant) s i op).isSome =
      (execute x.file m c (context ctx other) t i op).isSome) :
    Same b (commit x.file m c (context ctx grant) s i op)
      (commit x.file m c (context ctx other) t i op) := by
  cases l : execute x.file m c (context ctx grant) s i op <;>
    cases r : execute x.file m c (context ctx other) t i op <;>
    simp only [commit,l,r,Option.map_none,Option.map_some,Option.getD_some,Option.getD_none] at bit ⊢
  · exact same
  · cases bit
  · cases bit
  · obtain ⟨new,left⟩ := update ok l
    obtain ⟨next,right⟩ := update ok r
    have eq := visible (new.trans ((matched same access).trans next.symm))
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

end SoraSwap.CodeIntentSession
