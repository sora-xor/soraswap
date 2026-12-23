/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ClientCleanup
import SoraSwap.PublisherDecision

/-! A generated owned path carries its original device and inode suffix.
Each invocation of unlink-owned obtains independent observations. A refusal
before the final observation, including an I/O error, never calls unlink.
An absent name is acknowledged by lstat/open, without evidence of erasure.
The last flag records whether close and returning to the caller succeeded.
No implication from a failed return to a failed unlink is assumed. -/
namespace SoraSwap.PublisherCleanup

open FileIdentity (Stamp)
open PublisherDecision (Outcome accepted classify attempts)
open ClientCleanup.Projection (Sample single)

structure Target where
  name : String
  initial : Stamp

structure Check where
  before : Stamp
  opened : Stamp
  after : Stamp
  unlinkOK : Bool
  closeOK : Bool

inductive Probe where
  | refused
  | missing
  | observed (check : Check)

structure Plan where
  first : Probe
  retry : Probe

def sample (t : Target) (c : Check) : Sample :=
  ⟨t.name, some (t.initial.dev,t.initial.ino), c.before, c.opened, c.after⟩

def call (u : Nat) (t : Target) : Probe → Bool
  | .observed c => single u (sample t c)
  | _ => false

def removed (u : Nat) (t : Target) : Probe → Bool
  | .observed c => call u t (.observed c) && c.unlinkOK
  | _ => false

def ack (u : Nat) (t : Target) : Probe → Bool
  | .missing => true
  | .refused => false
  | .observed c => removed u t (.observed c) && c.closeOK

def visits (u : Nat) (t : Target) (p : Plan) :=
  if ack u t p.first then [p.first] else [p.first,p.retry]

def result (u : Nat) (t : Target) (p : Plan) :=
  classify (ack u t p.first) (ack u t p.retry)

def reclaimed (u : Nat) (t : Target) (p : Plan) :=
  (visits u t p).any (removed u t)

variable {u : Nat} {t : Target} {p : Plan} {x : Probe} {c : Check}

theorem visit_count : (visits u t p).length = attempts (result u t p) ∧
    (visits u t p).length ≤ 2 := by
  unfold visits result
  rw [PublisherDecision.count]
  split <;> simp

theorem no_retry (ok : ack u t p.first = true) :
    visits u t p = [p.first] ∧ result u t p = .first := by
  simp [visits,result,classify,ok]

theorem retry (bad : ack u t p.first = false) :
    visits u t p = [p.first,p.retry] ∧ accepted (result u t p) = false ∧
    (result u t p = .recovered ↔ ack u t p.retry = true) := by
  cases h : ack u t p.retry <;> simp [visits,result,classify,accepted,bad,h]

theorem success : result u t p = .first ↔ ack u t p.first = true := by
  rw [← PublisherDecision.acknowledged,result,PublisherDecision.first_only]

theorem authorized (called : call u t x = true) :
    ∃ a, x = .observed a ∧ a.before = a.opened ∧ a.opened = a.after ∧
      a.after.dev = t.initial.dev ∧ a.after.ino = t.initial.ino ∧
      a.after.kind = 32768 ∧ a.after.mode = 384 ∧ a.after.nlink = 1 ∧ a.after.uid = u := by
  cases x with
  | missing | refused => contradiction
  | observed a =>
    obtain ⟨before,after,suffix,kind,privateFile⟩ := ClientCleanup.single_iff.mp
      (show single u (sample t a) = true from called)
    obtain ⟨device,inode⟩ := Prod.mk.inj (Option.some.inj suffix)
    exact ⟨a,rfl,before,after,device.symm,inode.symm,kind,privateFile⟩

theorem replacement (mismatch : c.after.ino ≠ t.initial.ino ∨ c.after.dev ≠ t.initial.dev ∨
    c.before ≠ c.opened ∨ c.opened ≠ c.after ∨ c.after.nlink ≠ 1 ∨ c.after.mode ≠ 384 ∨
    c.after.uid ≠ u ∨ c.after.kind ≠ 32768) :
    call u t (.observed c) = false ∧ ack u t (.observed c) = false := by
  have refused : call u t (.observed c) = false := by
    rw [← Bool.not_eq_true]
    intro called
    obtain ⟨a,eq,valid⟩ := authorized called
    cases eq
    grind
  exact ⟨refused,by simp [ack,removed,refused]⟩

theorem publication {n : Nat} {fd path : Stamp}
    (checked : ClientOutput.outputCheck u n t.initial fd path)
    (called : call u t (.observed c) = true) :
    c.after.dev = path.dev ∧ c.after.ino = path.ino ∧ c.after.uid = path.uid ∧
    c.after.kind = path.kind ∧ c.after.mode = path.mode ∧ c.after.nlink = path.nlink := by
  exact ClientCleanup.publication_preserved (s := sample t c) (d := sample t c)
    (es := []) checked rfl (.inl called)

theorem effect (done : removed u t x = true) :
    call u t x = true ∧ ∃ a, x = .observed a ∧ a.unlinkOK = true := by
  cases x with
  | missing | refused => contradiction
  | observed a =>
    have ok := Bool.and_eq_true_iff.mp done
    exact ⟨ok.1,a,rfl,ok.2⟩

theorem effect_iff : reclaimed u t p = true ↔
    removed u t p.first = true ∨ (ack u t p.first = false ∧ removed u t p.retry = true) := by
  unfold reclaimed visits
  split <;> simp_all

theorem reclaimed_authorized (done : reclaimed u t p = true) :
    ∃ a, .observed a ∈ visits u t p ∧ a.unlinkOK = true ∧ single u (sample t a) = true := by
  obtain ⟨x,member,ok⟩ := List.any_eq_true.mp done
  obtain ⟨called,a,rfl,unlinked⟩ := effect ok
  exact ⟨a,member,unlinked,called⟩

theorem first_effect (ok : result u t p = .first) :
    reclaimed u t p = true ↔ p.first ≠ .missing := by
  have h := success.mp ok
  rw [reclaimed,(no_retry h).1]
  cases e : p.first <;> simp [e,ack] at h ⊢
  · rfl
  · exact h.1

theorem missing (x : Probe) :
    result u t ⟨.missing,x⟩ = .first ∧ reclaimed u t ⟨.missing,x⟩ = false := by
  exact ⟨rfl,rfl⟩

theorem recovered (bad : ack u t p.first = false) (ok : removed u t p.retry = true) :
    reclaimed u t p = true ∧ accepted (result u t p) = false := by
  exact ⟨effect_iff.mpr (.inr ⟨bad,ok⟩),(retry bad).2.1⟩

theorem late_failure (called : call u t (.observed c) = true)
    (gone : c.unlinkOK = true) (error : c.closeOK = false) :
    let plan : Plan := ⟨.observed c,.missing⟩
    reclaimed u t plan = true ∧ result u t plan = .recovered := by
  simp [reclaimed,visits,result,classify,ack,removed,called,gone,error]

end SoraSwap.PublisherCleanup
