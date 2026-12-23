/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeReferralPrivacy
import SoraSwap.CodeReferralRead

/-! Members whose owner identity may be inspected by a claim form a
scope. Other owner identities can vary even when a parent or a funding
target is chosen adaptively. Keep public statistics and links fixed. -/
namespace SoraSwap.CodeReferralSession
open CodePolicy (Loaded)
open CodeReferralHistory (Attempt permitted)
open CodeReferralRead (counters visible View publicRow)
open CodeReferralSelect (Frame input base)
open CodeReferralPrivacy (mask keep)
open CodeReferralCommit (execute commit)
open ReferralExecution (Member Book Config Registry put creditTo)
open CodeReferralPlan (plan distribute enroll)

variable {n m : Nat}

abbrev Scope (m : Nat) := Fin m → Prop

def within (b : Scope m) (a : Attempt n m) := a.call = .claim → b a.member

structure Row (b : Scope m) (i : Fin m) (u v : Member n m) : Prop where
  present : u.owner.isSome = v.owner.isSome
  links : u.parent = v.parent
  pending : u.pending = v.pending
  earned : u.earned = v.earned
  paid : u.paid = v.paid
  count : u.count = v.count
  identity : b i → u.owner = v.owner

def Same (b : Scope m) (u v : Book n m) := ∀ i, Row b i (u i) (v i)

def context (a : Attempt n m) (auth : Ledger.Admit n) := {a with auth}

variable {b : Scope m} {u v : Book n m} {c : Config n} {a : Attempt n m}
  {d : Option Nat} {s t : Registry n m} {x : Loaded} {grant other : Ledger.Admit n}

theorem role (a : Attempt n m) (grant : Ledger.Admit n) :
    permitted (context a grant) = permitted a := by rfl

theorem view (same : Same b u v) (f : Frame n m) (r : View m) :
    visible {f with book := u} r = visible {f with book := v} r := by
  cases r with
  | main | config => rfl
  | mirror i =>
    have counts (j : Fin m) : counters (u j) = counters (v j) := by
      simp only [counters,(same j).pending,(same j).earned,(same j).paid,(same j).count]
    simp only [visible,publicRow,(same i).present,(same i).links,counts]

private theorem flag {α β : Type} {x y : Option α} (h : x.isSome = y.isSome) (z : β) :
    x.map (fun _ => z) = y.map (fun _ => z) := by
  cases x <;> cases y <;> first | rfl | contradiction

theorem masked (same : Same b u v) (access : within b a) :
    mask (input d c u (context a grant)) = mask (input d c v (context a other)) := by
  have own (i : Fin m) := flag (same i).present a.actor
  have link (i : Fin m) := (same i).links
  have qty (i : Fin m) := (same i).pending
  cases h : a.call with
  | bind parent =>
    cases parent <;> simp only [mask,input,context,h,base,Frame.mk.injEq,true_and,and_true]
    all_goals funext j; simp only [keep,own]
  | accrue =>
    simp only [mask,input,context,h,base,Frame.mk.injEq,true_and,and_true]
    funext j
    simp only [keep,own,link]
  | claim =>
    simp only [mask,input,context,h,base,Frame.mk.injEq,true_and,and_true]
    funext j
    by_cases eq : j = a.member
    · simp [keep,eq,(same a.member).identity (access h),qty]
    · simp [keep,eq]

theorem update (same : Same b u v) {i : Fin m} {r l : Member n m} (eq : Row b i r l) :
    Same b (put u i r) (put v i l) := by
  intro j
  by_cases h : j = i
  · simpa [put,h] using eq
  · simpa [put,h] using same j

theorem credit (same : Same b u v) (i : Fin m) (q : Nat) :
    Same b (creditTo u i q) (creditTo v i q) := by
  unfold creditTo
  split
  · have eq := same i
    exact update same ⟨eq.present,eq.links,congrArg (· + q) eq.pending,
      congrArg (· + q) eq.earned,eq.paid,eq.count,eq.identity⟩
  · exact same

theorem share (same : Same b u v) (f : Frame n m) :
    Same b (distribute {f with book := u}) (distribute {f with book := v}) := by
  simp only [distribute,Frame.row,(same f.member).links,Frame.portion,Frame.left]
  cases (v f.member).parent with
  | none => exact credit same _ _
  | some p => exact credit (credit same _ _) p _

open CodeReferralExecution (Proposal)

private theorem unpack {z : Prop} [Decidable z] {p q : Proposal n m}
    (h : (if z then some p else none) = some q) : p = q := by
  split at h <;> cases h
  rfl

theorem books (same : Same b u v) (f : Frame n m) {p q : Proposal n m}
    (one : plan {f with book := u} = some p) (two : plan {f with book := v} = some q) :
    Same b p.book q.book := by
  cases h : f.method <;> simp only [plan,h] at one two <;> try contradiction
  case accrue =>
    rw [← unpack one,← unpack two]
    exact share same f
  case claim =>
    rw [← unpack one,← unpack two]
    have eq := same f.member
    apply update same
    exact ⟨eq.present,eq.links,rfl,eq.earned,show (u f.member).paid + (u f.member).pending =
      (v f.member).paid + (v f.member).pending by rw [eq.paid,eq.pending],
      congrArg (· + 1) eq.count,eq.identity⟩
  case bind =>
    rw [← unpack one,← unpack two]
    exact update same ⟨rfl,(same f.member).links,rfl,rfl,rfl,rfl,fun _ => rfl⟩
  case parent =>
    rw [← unpack one,← unpack two]
    exact update same ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩

theorem replaceBook (d : Option Nat) (c : Config n) (u v : Book n m) (a : Attempt n m)
    (grant : Ledger.Admit n) :
    input d c v (context a grant) = {input d c u a with book := v} := by
  simp only [input,context]
  cases a.call with
  | bind p => cases p <;> rfl
  | _ => rfl

theorem preserve (ok : CodeReferralImage.Checked x) (same : Same b s.book t.book)
    (decision : (execute x.file d c s (context a grant)).isSome =
      (execute x.file d c t (context a other)).isSome) :
    Same b (commit x.file d c s (context a grant)).book
      (commit x.file d c t (context a other)).book := by
  unfold commit
  cases left : execute x.file d c s (context a grant) <;>
    cases right : execute x.file d c t (context a other) <;>
    rw [left,right] at decision <;> try contradiction
  · exact same
  · obtain ⟨_,p,one,_,saved,_,_⟩ := CodeReferralCommit.applied ok left
    obtain ⟨_,q,two,_,copied,_,_⟩ := CodeReferralCommit.applied ok right
    rw [CodeReferralPlan.proposed ok,replaceBook d c s.book] at one two
    rw [Option.getD_some,Option.getD_some,← saved,← copied]
    exact books same (input d c s.book a) one two

end SoraSwap.CodeReferralSession
