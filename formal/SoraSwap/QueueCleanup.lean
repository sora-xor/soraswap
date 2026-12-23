/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueWindow

/-! Moving every overlapping cleanup to the end of the writer
interval preserves the ordered live rows and all subsequent fee
decisions. Do not equate cache representations. -/
namespace SoraSwap.QueueCleanup

open QueueRows (erase total)
open QueueStore (Store Valid release accepts)
open QueueSnapshot (View Event Cut action next)
open QueueGate (Run Machine)
open QueueLifecycle (Result clear)
open QueueWindow (Window cleaned journals idle)

variable {α : Type} {c : Cut α} {v : View α} {ids : List Nat} {s t : Store}
  {es : List (Event α)} {b : Bool} {ys : List Result}

theorem rows (s : Store) (is : List Nat) :
    (clear s is).live = s.live.filter (fun x => !is.contains x.1) := by
  induction is generalizing s with
  | nil =>
    change s.live = _
    exact (List.filter_eq_self.mpr (by simp)).symm
  | cons i is ih =>
    change (clear (release s i) is).live = _
    rw [ih,QueueStore.remaining,erase,List.filter_filter]
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr; simp <;> grind

theorem commute (s : Store) (is js : List Nat) :
    (clear (clear s is) js).live = (clear (clear s js) is).live := by
  simp only [rows,List.filter_filter]
  apply List.filter_congr
  intro _ _
  exact Bool.and_comm _ _

theorem repeated (s : Store) (is js : List Nat) :
    (clear (clear (clear s is) js) is).live = (clear (clear s is) js).live := by
  simp only [rows,List.filter_filter]
  apply List.filter_congr
  intro _ _
  apply Bool.eq_iff_iff.mpr; simp <;> grind

theorem same (left : Valid s) (right : Valid t) (eq : s.live = t.live)
    (i : Nat) (q : QueueStore.Quote) : accepts s i q = accepts t i q := by
  apply Bool.eq_iff_iff.mpr
  rw [QueueStore.verdict left,QueueStore.verdict right,eq]

theorem normalize (win : Window v ids b es) (s : Store) :
    (QueueLifecycle.run s (es.map action)).1.live =
      (clear (clear s (if b then ids else [])) (cleaned es)).live := by
  induction win generalizing s with
  | done => rfl
  | wait _ ih => exact ih s
  | @clean b es i _ ih =>
    change (QueueLifecycle.run (release s i) (es.map action)).1.live =
      (clear (release (clear s (if b then ids else [])) i) (cleaned es)).live
    rw [ih,rows,rows (release (clear s _) _)]
    exact congrArg (fun rs => rs.filter (fun x => !(cleaned es).contains x.1))
      (commute s [i] (if b then ids else []))
  | sweep _ ih => exact ih (clear s ids)

theorem retirement (run : Run ⟨.writer c v ids .begin,s⟩ es ys ⟨.idle (next c v),t⟩)
    (ok : QueueOwnership.Good ⟨.writer c v ids .begin,s⟩) (win : Window v ids true es) :
    Valid t ∧ t.live = (clear (clear s ids) (cleaned es)).live ∧
    (∀ k, total t.live k ≤ total (clear s ids).live k) ∧
    (∀ i q, accepts t i q = accepts (clear (clear s ids) (cleaned es)) i q) := by
  have eq := normalize win s
  have order : QueueLifecycle.run s (es.map action) = (t,ys) := QueueAtomic.store run ok
  rw [order] at eq
  have valid := (QueueOwnership.history ok run).1
  obtain ⟨after,amounts,_⟩ := QueueLifecycle.sweep (QueueLifecycle.sweep ok.1 ids).1 (cleaned es)
  exact ⟨valid,eq,fun k => by rw [show t.live = _ from eq]; exact amounts k,same valid after eq⟩

theorem completed {m : Machine α} (run : Run ⟨.writer c v ids .begin,s⟩ es ys m)
    (ok : QueueOwnership.Good ⟨.writer c v ids .begin,s⟩) (last : idle m.gate) :
    ∃ front back left right t, es = front ++ back ∧ ys = left ++ right ∧
      journals front = [(v,ids)] ∧ Valid t ∧ t.live = (clear (clear s ids) (cleaned front)).live ∧
      Run ⟨.idle (next c v),t⟩ back right m := by
  obtain ⟨l,r,a,b,f,rfl,rfl,win,first,rest⟩ := QueueWindow.extract run last rfl
  obtain ⟨valid,eq,_⟩ := retirement first ok win
  exact ⟨l,r,a,b,f,rfl,rfl,QueueWindow.once win,valid,eq,rest⟩

end SoraSwap.QueueCleanup
