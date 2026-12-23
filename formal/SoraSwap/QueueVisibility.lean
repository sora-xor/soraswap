/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueLifecycle
import SoraSwap.QueueSponsor
import SoraSwap.SponsorPrivacy

/-! Compare the fee-store verdict without revealing all charge maps.
Only the candidate's membership and the per-resource projections in
entrypoint order matter. Detailed diagnostic strings are excluded. -/
namespace SoraSwap.QueueVisibility

open QueueRows (Resource Hold Rows ids keys amounts total ordered)
open QueueStore (Store Quote Valid accepts)
open QueueLifecycle (Action)

def select (k : Resource) (x : Nat × Hold) :=
  (x.2.lookup k).map fun value => (x.1,value)

def entries (xs : Rows) (k : Resource) := xs.filterMap (select k)

def projected (xs : Rows) (k : Resource) := entries (ordered xs) k

def Related (q r : Quote) :=
  q.charges = r.charges ∧ ∀ k ∈ keys q.charges, q.limit k = r.limit k

def Same (d : Resource → Prop) (targets : Nat → Prop) (s t : Store) :=
  (∀ i, targets i → (i ∈ ids s.live ↔ i ∈ ids t.live)) ∧
  ∀ k, d k → (entries s.live k).Perm (entries t.live k)

variable {k : Resource} {xs ys : Rows} {s t : Store} {q r : Quote}
  {i : Nat} {d : Resource → Prop} {targets : Nat → Prop}

theorem increasing (unique : (ids xs).Nodup) (k : Resource) :
    (projected xs k).Pairwise (fun a b => a.1 < b.1) := by
  have perm : (ordered xs).Perm xs := List.mergeSort_perm ..
  have distinct : (ordered xs).Pairwise (fun a b => a.1 ≠ b.1) :=
    List.pairwise_map.mp (show (ids (ordered xs)).Nodup from
      (perm.map Prod.fst).nodup_iff.mpr unique)
  apply ((QueueRows.sorted xs).and distinct).filterMap (select k)
  intro a b lt y hy z hz
  simp [select] at hy hz
  grind

theorem order (left : (ids xs).Nodup) (right : (ids ys).Nodup)
    (same : (entries xs k).Perm (entries ys k)) : projected xs k = projected ys k := by
  have perm (rs : Rows) : (projected rs k).Perm (entries rs k) :=
    (List.mergeSort_perm ..).filterMap (select k)
  apply List.Perm.eq_of_pairwise _ (increasing left k) (increasing right k)
    ((perm xs).trans (same.trans (perm ys).symm))
  intros; omega

theorem values (xs : Rows) (k : Resource) : (projected xs k).map Prod.snd = amounts xs k := by
  simp [projected,amounts,entries,List.map_filterMap,select,Function.comp_def]

theorem verdict (left : Valid s) (right : Valid t)
    (identity : i ∈ ids s.live ↔ i ∈ ids t.live)
    (holds : ∀ k ∈ keys q.charges, (entries s.live k).Perm (entries t.live k))
    (limits : Related q r) : accepts s i q = accepts t i r := by
  apply Bool.eq_iff_iff.mpr
  rw [QueueStore.verdict left,QueueStore.verdict right]
  unfold QueueStore.Admissible
  rw [identity,← limits.1]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro k
  apply forall_congr'
  intro mem
  have trace : amounts s.live k = amounts t.live k := by
    rw [← values,← values,order left.1 right.1 (holds k mem)]
  rw [QueueStore.Room,QueueStore.Room,total,total,trace,limits.1,limits.2 k mem]

theorem sponsor {f : SponsorCapacity.Terms} {req : SponsorPolicy.Request}
    {m z : SponsorCapacity.Book} {b : FeeLimits.Bill}
    (same : SponsorPrivacy.Agree f req m z (FeeDraft.components b)) :
    Related (QueueSponsor.direct f req m b) (QueueSponsor.direct f req z b) := by
  refine ⟨rfl,fun k mem => ?_⟩
  obtain ⟨x,included,budget,lookup,kind⟩ := QueueSponsor.only mem
  obtain ⟨vault,counters⟩ := same x included budget lookup
  rcases kind with rfl | ⟨w,key,rfl⟩
  · simp [QueueSponsor.direct,QueueSponsor.capacity,lookup,vault]
  · simp [QueueSponsor.direct,QueueSponsor.capacity,lookup,counters w key]

end SoraSwap.QueueVisibility
