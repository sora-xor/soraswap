/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueCleanup
import SoraSwap.QueueUsers

/-! Compare the physical queue at writer release with the batch at
writer entry. A published hash can already have been cleared by an
independent cleanup. Funding checks refer to the original holds. -/
namespace SoraSwap.QueueInterval

open QueueSnapshot (View Cut Event next)
open QueueStore (Valid Store)
open QueueLifecycle (clear Result)
open QueueGate (Machine Run)
open QueueWindow (Window cleaned)
open QueueRows (total Resource)
open SigningFiles (Bytes)
open QueueMixed (Entry Batch publish)
open QueueBacking (Covers)
open FeeLedger (Layout)

variable {α : Type}

structure Interval (c : Cut α) (v : View α) (ids : List Nat) (s t : Store)
    (es : List (Event α)) (ys : List Result) : Prop where
  start : QueueOwnership.Good ⟨.writer c v ids .begin,s⟩
  trace : Run ⟨.writer c v ids .begin,s⟩ es ys ⟨.idle (next c v),t⟩
  window : Window v ids true es

variable {c : Cut α} {v : View α} {ids js : List Nat} {s t : Store}
  {es : List (Event α)} {ys : List Result} {m : Machine α}

theorem isolate (run : Run ⟨.writer c v ids .begin,s⟩ es ys m)
    (ok : QueueOwnership.Good ⟨.writer c v ids .begin,s⟩) (last : QueueWindow.idle m.gate) :
    ∃ front back left right u, es = front ++ back ∧ ys = left ++ right ∧
      Interval c v ids s u front left ∧ Run ⟨.idle (next c v),u⟩ back right m := by
  obtain ⟨l,r,a,b,f,rfl,rfl,win,first,rest⟩ := QueueWindow.extract run last rfl
  exact ⟨l,r,a,b,f,rfl,rfl,⟨ok,first,win⟩,rest⟩

theorem subset (s : Store) (included : ∀ i ∈ js, i ∈ ids) :
    (clear (clear s js) ids).live = (clear s ids).live := by
  simp only [QueueCleanup.rows,List.filter_filter]
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp
  grind

theorem less (span : Interval c v ids s t es ys) (included : ∀ i ∈ js, i ∈ ids)
    (k : Resource) : total t.live k ≤ total (clear s js).live k := by
  have late := (QueueCleanup.retirement span.trace span.start span.window).2.2.1 k
  have early := (QueueLifecycle.sweep (QueueLifecycle.sweep span.start.1 js).1 ids).2.1 k
  rw [subset s included] at early
  exact Nat.le_trans late early

theorem gone (span : Interval c v ids s t es ys) {i : Nat} (mem : i ∈ ids) :
    i ∉ QueueRows.ids t.live := by
  rw [(QueueCleanup.retirement span.trace span.start span.window).2.1]
  simp [QueueRows.ids,QueueCleanup.rows]
  grind

theorem stable (span : Interval c v ids s t es ys) :
    Valid t ∧ QueueSnapshot.Ready (next c v) ∧ QueueWindow.journals es = [(v,ids)] := by
  have final := QueueOwnership.history span.start span.trace
  exact ⟨final.1,final.2,QueueWindow.once span.window⟩

variable {n : Nat} {l : Layout n} {ps : List Bytes} {xs : List (Entry n)}
  {pre : Cut (SponsorPayment.Store n)} {post : View (SponsorPayment.Store n)}
  {events : List (Event (SponsorPayment.Store n))} {r : FeeFunding.Reserve n}

structure Settlement (l : Layout n) (ps : List Bytes) (pre : Cut (SponsorPayment.Store n))
    (post : View (SponsorPayment.Store n)) (ids : List Nat) (s t : Store)
    (events : List (Event (SponsorPayment.Store n))) (ys : List Result) (xs : List (Entry n)) : Prop where
  span : Interval pre post ids s t events ys
  batch : Batch l ps s pre.value.world xs post.world
  includes : ∀ i ∈ xs.map QueueMixed.id, i ∈ ids

theorem custody (ok : Settlement l ps pre post ids s t events ys xs) (unique : ps.Nodup)
    (start : Covers l ps s pre.value.world r) : Covers l ps t post.world r := by
  intro a i
  have alone := QueueBacking.preserved ok.batch ok.span.start.1 unique start a i
  have le := less ok.span ok.includes (QueueAuthority.key a i)
  unfold QueueBacking.required publish at alone
  unfold QueueBacking.required
  omega

theorem authority (ok : Settlement l ps pre post ids s t events ys xs) (a : Bytes) (i : Fin n) :
    total t.live (QueueAuthority.key a i) + (xs.map (QueueMixed.direct a i)).sum ≤
      total s.live (QueueAuthority.key a i) := by
  have all := (QueueBudget.authorized ok.batch ok.span.start.1 a i).2
  have le := less ok.span ok.includes (QueueAuthority.key a i)
  exact Nat.le_trans (Nat.add_le_add_right le _) all

theorem budgets (ok : Settlement l ps pre post ids s t events ys xs)
    {p a : Bytes} {w : SponsorCapacity.Window} {floor cap : Nat}
    (vault : total s.live (.vault p a) + floor ≤ (pre.value.world.book p a).vault)
    (window : total s.live (.window p a w) + (pre.value.world.book p a).spent w ≤ cap) :
    total t.live (.vault p a) + floor ≤ (post.world.book p a).vault ∧
    total t.live (.window p a w) + (post.world.book p a).spent w ≤ cap := by
  have cash := less ok.span ok.includes (.vault p a)
  have usage := less ok.span ok.includes (.window p a w)
  have bounds := QueueBudget.residual ok.batch ok.span.start.1 p a w
  unfold publish at bounds
  omega

end SoraSwap.QueueInterval
