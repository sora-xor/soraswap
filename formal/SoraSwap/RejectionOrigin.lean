/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.RejectionOutput

/-! Only the original pre-work authority record is carried to
a paid rejection. No later controller record becomes that record.
The supplied trace must account for all meter operations. -/
namespace SoraSwap.RejectionOrigin

open RejectionMeter (Event Meter Record run step direct start attempted)
open RejectionSource (Source Attempt)
open RejectionOverlay (Controls Posting)
open RejectionOutput (Applied Report Terminal)

def records : Event → Option Record
  | .reserve _ a => some a
  | _ => none

def authorityRecords (es : List Event) := (RejectionMeter.direct es).filterMap records

variable {cap : Option Nat} {es : List Event} {m t : Meter}

theorem origin (live : m.closed = false) (ok : run cap m es = some t) :
    t.authority.toList = m.authority.toList ++ authorityRecords es := by
  induction es generalizing m with
  | nil => cases ok; simp [authorityRecords,direct]
  | cons e es ih =>
    obtain ⟨v,h,tail⟩ := Option.bind_eq_some_iff.mp ok
    cases e with
    | close =>
      simp [step,live] at h
      subst v
      rw [RejectionMeter.stable rfl] at tail
      cases tail
      simp [authorityRecords,direct]
    | _ =>
      simp [step,live] at h
      have back := ih (m := v) (by rw [← h.2]) tail
      obtain ⟨pre,rfl⟩ := h
      simp [authorityRecords,direct,records] at back ⊢
      grind [records]

theorem before {room : RejectionMeter.Room} {a : Record} {left right : List Event}
    (ok : run cap start (left ++ .reserve room a :: right) = some t)
    (openAt : .close ∉ left) : (left.any attempted = false ∧ t.authority = some a) := by
  have split (m : Meter) (xs ys : List Event) :
      run cap m (xs ++ ys) = (run cap m xs).bind (fun v => run cap v ys) := by
    induction xs generalizing m with
    | nil => rfl
    | cons e xs ih =>
      simp only [List.cons_append,run]
      cases step cap m e <;> simp [ih]
  have clean (xs : List Event) (h : .close ∉ xs) : direct xs = xs := by
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      cases e <;> simp [direct] at h ⊢ <;> exact ih h
  have live (xs : List Event) (h : .close ∉ xs) {u v : Meter}
      (no : u.closed = false) (r : run cap u xs = some v) : v.closed = false := by
    induction xs generalizing u with
    | nil => cases r; exact no
    | cons e xs ih =>
      obtain ⟨z,k,rest⟩ := Option.bind_eq_some_iff.mp r
      apply ih (fun mem => h (List.mem_cons_of_mem _ mem)) _ rest
      cases e <;> simp [step,no] at k h <;> rw [← k.2]
  rw [split] at ok
  obtain ⟨u,pre,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,res,tail⟩ := Option.bind_eq_some_iff.mp rest
  have ready := live left openAt rfl pre
  obtain ⟨none,_,got,_⟩ := RejectionMeter.reserve ready res
  have any := (RejectionMeter.measured pre).2.2.2.2
  rw [clean _ openAt,none] at any
  refine ⟨any.symm,?_⟩
  have closed : v.closed = false := by simp [step,ready] at res; rw [← res.2]
  have h := origin closed tail
  rw [got] at h
  cases e : t.authority <;> simp [e] at h <;> grind

variable {n : Nat} {x : Source} {a : Attempt} {h : Controls} {p : Posting n} {l : FeeLedger.Layout n}
    {auth : Ledger.Admit n} {s : Ledger.State n} {r : Terminal} {y : Report n}

theorem restored (ran : run cap start es = some m) (ok : Applied x a h l auth s m r y p) :
    y.controller.toList = authorityRecords es ∧ (authorityRecords es).length ≤ 1 ∧
    (direct es).any attempted = true ∧
    p.work.count = ((direct es).map RejectionMeter.count).sum ∧
    p.gas = ((direct es).map RejectionMeter.charge).sum +
      ((direct es).map RejectionMeter.controller).sum ∧ p.gas ≤ FeeSchedule.max64 := by
  have h : y.controller.toList = authorityRecords es := by
    rw [ok.controller,origin rfl ran]
    rfl
  exact ⟨h,by rw [← h]; cases y.controller <;> simp,
    RejectionSource.basis ran ok.funded.selected ok.funded.gas⟩

end SoraSwap.RejectionOrigin
