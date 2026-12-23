/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueSponsor
import SoraSwap.QueueLifecycle
import SoraSwap.SponsorQuote

/-! Relate a posted fee row to its original hold. Use the quote's
terms and windows. Releasing a hold refunds the difference between
the bound and the actual charge, even if other entries arrived later. -/
namespace SoraSwap.QueueSettlement

open SigningFiles (Bytes)
open QueueRows (Resource total cost keys)
open QueueStore (Store Valid reserve release)
open QueueSponsor (direct charge)
open SponsorHistory (Row Verified byProgram counted)
open SponsorCapacity (Window Budget)
open FeeLedger (Layout)

variable {n : Nat}

def quote (x : Row n) := direct x.host.terms x.request x.snapshot x.quote

def Linked (s : Store) (i : Nat) (x : Row n) :=
  s.live.lookup i = some (quote x).charges

def used (x : Row n) : Resource → Nat
  | .vault p a => byProgram p a x
  | .window p a w => counted p a w x
  | _ => 0

variable {l : Layout n} {ps : List Bytes} {b c : SponsorPayment.Store n}
  {s u : Store} {x : Row n} {i : Nat} {a : Bytes}

theorem linked (valid : Valid s) (ok : reserve s i (quote x) = some u) :
    Linked u i x := by
  simp [Linked,(QueueStore.posted valid ok).2]

theorem covered (ok : Verified l ps b x c) (a : Bytes) :
    SponsorHistory.cost a x ≤ charge x.quote a := by
  rw [charge,SponsorAdmission.totals]
  exact SponsorAdmission.dominated ok.bounded a

theorem vault (ok : Verified l ps b x c) (p a : Bytes) :
    byProgram p a x ≤ cost (quote x).charges (.vault p a) := by
  by_cases pos : 0 < byProgram p a x
  · unfold byProgram at pos ⊢
    split at pos <;> try contradiction
    rename_i eq
    subst p
    have le := covered ok a
    have use := Nat.lt_of_lt_of_le pos le
    obtain ⟨d,found,_⟩ := QueueSponsor.usable ok.admitted use
    have exact := QueueSponsor.exact (QueueSponsor.selected x.snapshot use found).1
    simp only [ite_true]
    exact Nat.le_trans le (Nat.le_of_eq exact.symm)
  · omega

theorem window (ok : Verified l ps b x c) (p a : Bytes) (w : Window) :
    counted p a w x ≤ cost (quote x).charges (.window p a w) := by
  simp only [counted]
  cases e : x.host.terms.lookup x.request.program x.request.revision a with
  | none => simp
  | some d =>
    by_cases key : w ∈ SponsorCapacity.keys x.request d
    · simp [key,byProgram]
      split
      · rename_i same
        subst p
        have le := covered ok a
        by_cases pos : 0 < charge x.quote a
        · have exact := QueueSponsor.exact ((QueueSponsor.selected x.snapshot pos e).2 _ key)
          exact Nat.le_trans le (Nat.le_of_eq exact.symm)
        · omega
      · exact Nat.zero_le _
    · simp [key]

theorem covers (ok : Verified l ps b x c) (k : Resource) :
    used x k ≤ cost (quote x).charges k := by
  cases k with
  | vault p a => exact vault ok p a
  | window p a w => exact window ok p a w
  | _ => exact Nat.zero_le _

theorem consumed (ok : Verified l ps b x c) (valid : Valid s) (held : Linked s i x)
    (k : Resource) :
    total (release s i).live k + used x k ≤ total s.live k := by
  rw [← (QueueStore.returned valid held k).1]
  exact Nat.add_le_add_left (covers ok k) _

theorem fresh (ok : Verified l ps b x c) (valid : Valid s)
    (held : reserve s i (quote x) = some u) (same : x.snapshot = b.book)
    (pos : 0 < charge x.quote a) :
    ∃ d, x.host.terms.lookup x.request.program x.request.revision a = some d ∧
      total (release u i).live (.vault x.request.program a) + d.reserve ≤
        (c.book x.request.program a).vault ∧
      ∀ w cap, (w,cap) ∈ SponsorCapacity.windows x.request d →
        total (release u i).live (.window x.request.program a w) +
          (c.book x.request.program a).spent w ≤ cap := by
  obtain ⟨d,found,_⟩ := QueueSponsor.usable ok.admitted pos
  have actual := covered ok a
  have space := QueueSponsor.vault valid held pos found
  have debit := SponsorHistory.posting ok x.request.program a
  simp only [byProgram,ite_true] at debit
  rw [same] at space
  rw [(QueueStore.rollback valid held).2.1]
  refine ⟨d,found,by omega,?_⟩
  intro w cap mem
  have room := QueueSponsor.window valid held pos found mem
  rw [same] at room
  have key := (SponsorCapacity.membership x.request d w).mpr ⟨cap,mem⟩
  have eq := SponsorHistory.counter ok x.request.program a w
  simp [counted,found,key,byProgram] at eq
  omega

end SoraSwap.QueueSettlement
