/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueRows

/-! Fee admission under the queue mutation lock. All resources are
checked against this attempt's capacities before the store changes.
Only the transaction identifier and ordered charge maps survive. -/
namespace SoraSwap.QueueStore

open QueueRows (Resource Hold Rows ids keys cost erase total count amounts)
open QueueDecimal (Prefixes)
open QueueCache (Cell)
open FeeDecimal (Fits)

structure Quote where
  charges : Hold
  limit : Resource → Nat

structure Store where
  live : Rows
  index : Resource → Cell

def Valid (s : Store) :=
  (ids s.live).Nodup ∧ ∀ k, QueueCache.Valid (s.index k) (count s.live k) (total s.live k)

def empty : Store := ⟨[],fun _ => QueueCache.empty⟩

def check (s : Store) (q : Quote) (k : Resource) :=
  (QueueCache.required (s.index k) (fun _ => amounts s.live k) (cost q.charges k)).any
    (fun v => decide (v ≤ q.limit k))

def accepts (s : Store) (i : Nat) (q : Quote) :=
  !(ids s.live).contains i && (keys q.charges).all (check s q)

def insert (s : Store) (i : Nat) (h : Hold) : Store :=
  ⟨(i,h) :: s.live,fun k => QueueCache.insert (s.index k) (cost h k)⟩

def reserve (s : Store) (i : Nat) (q : Quote) :=
  if accepts s i q then some (insert s i q.charges) else none

def release (s : Store) (i : Nat) : Store :=
  match s.live.lookup i with
  | none => s
  | some h => ⟨erase i s.live,fun k => QueueCache.remove (s.index k) (cost h k)⟩

def Room (xs : Rows) (q : Quote) (k : Resource) :=
  Prefixes 0 (amounts xs k) ∧ Fits (total xs k + cost q.charges k) ∧
    total xs k + cost q.charges k ≤ q.limit k

def Admissible (xs : Rows) (i : Nat) (q : Quote) :=
  i ∉ ids xs ∧ ∀ k ∈ keys q.charges, Room xs q k

variable {s u : Store} {i : Nat} {q : Quote} {h : Hold} {k : Resource}

theorem initial : Valid empty :=
  ⟨by simp [empty,ids],fun _ => by
    simpa [empty,total,count,amounts,QueueRows.ordered] using QueueCache.vacant⟩

theorem enough (valid : Valid s) : check s q k = true ↔ Room s.live q k := by
  rw [check,Option.any_eq_true]
  simp only [QueueCache.exact (xs := amounts s.live k) (valid.2 k),decide_eq_true_eq,Room,total]
  grind

theorem verdict (valid : Valid s) :
    accepts s i q = true ↔ Admissible s.live i q := by
  simp [accepts,Admissible,List.all_eq_true,enough valid]

theorem exact (valid : Valid s) : reserve s i q = some u ↔
    Admissible s.live i q ∧ insert s i q.charges = u := by
  simp [reserve,verdict valid]

theorem posted (valid : Valid s) (ok : reserve s i q = some u) :
    Valid u ∧ u.live = (i,q.charges) :: s.live := by
  obtain ⟨⟨fresh,_⟩,rfl⟩ := (exact valid).mp ok
  refine ⟨⟨List.nodup_cons.mpr ⟨fresh,valid.1⟩,fun k => ?_⟩,rfl⟩
  obtain ⟨add,more⟩ := QueueRows.movement
    (List.Perm.refl ((i,q.charges) :: s.live)) k
  simp only [insert,add,more]
  exact QueueCache.inserted (valid.2 k) _

theorem accounted (valid : Valid s) (ok : reserve s i q = some u) (k : Resource) :
    total u.live k = total s.live k + cost q.charges k ∧
    count u.live k = count s.live k + QueueCache.mark (cost q.charges k) := by
  rw [(posted valid ok).2]
  exact QueueRows.movement (.refl _) _

theorem bounded (valid : Valid s) (ok : reserve s i q = some u)
    (mem : k ∈ keys q.charges) : Fits (total u.live k) ∧ total u.live k ≤ q.limit k := by
  rw [(accounted valid ok k).1]
  exact (((exact valid).mp ok).1.2 k mem).2

theorem duplicate (present : i ∈ ids s.live) (q : Quote) :
    reserve s i q = none := by
  simp [reserve,accepts,present]

theorem remaining (s : Store) (i : Nat) :
    (release s i).live = erase i s.live := by
  unfold release
  cases e : s.live.lookup i with
  | none => exact (QueueRows.untouched (QueueRows.miss.mp e)).symm
  | some h => rfl

theorem released (valid : Valid s) (i : Nat) : Valid (release s i) := by
  unfold release
  cases e : s.live.lookup i with
  | none => exact valid
  | some h =>
    refine ⟨QueueRows.unique_after valid.1 i,fun k => ?_⟩
    obtain ⟨sum,number⟩ := QueueRows.movement (QueueRows.found valid.1 e) k
    have ok := valid.2 k
    rw [sum,number] at ok
    exact QueueCache.removed ok QueueRows.vacant

theorem returned (valid : Valid s) (read : s.live.lookup i = some h) (k : Resource) :
    total (release s i).live k + cost h k = total s.live k ∧
    count (release s i).live k + QueueCache.mark (cost h k) = count s.live k := by
  obtain ⟨sum,number⟩ := QueueRows.movement (QueueRows.found valid.1 read) k
  rw [remaining]
  exact ⟨sum.symm,number.symm⟩

theorem absent (gone : i ∉ ids s.live) : release s i = s := by
  simp [release,QueueRows.miss.mpr gone]

theorem idempotent (s : Store) (i : Nat) : release (release s i) i = release s i := by
  apply absent
  rw [remaining]
  exact QueueRows.erased i s.live

theorem rollback (valid : Valid s) (ok : reserve s i q = some u) :
    Valid (release u i) ∧ (release u i).live = s.live ∧
    ∀ j x, accepts (release u i) j x = accepts s j x := by
  obtain ⟨valid',live⟩ := posted valid ok
  have erased := QueueRows.untouched ((exact valid).mp ok).1.1
  have eq : (release u i).live = s.live := by
    rw [remaining,live,erase,List.filter_cons]
    simpa only [erase,bne_self_eq_false,Bool.false_eq_true,ite_false] using erased
  have good := released valid' i
  refine ⟨good,eq,fun j x => ?_⟩
  exact Bool.eq_iff_iff.mpr (by rw [verdict good,verdict valid,eq])

end SoraSwap.QueueStore
