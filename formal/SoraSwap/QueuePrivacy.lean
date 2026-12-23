/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueVisibility
import SoraSwap.QueueAuthority

/-! Preserve the sequence of fee verdicts under changes outside the
observed resources. Repeated attempts, failed pending insertion and
independent retirement are included. A shared budget is observable. -/
namespace SoraSwap.QueuePrivacy

open QueueRows (Resource Hold Rows ids keys erase)
open QueueStore (Store Valid release reserve insert)
open QueueLifecycle (Action step run clear)
open QueueVisibility (Related Same select entries)

inductive Paired (d : Resource → Prop) (targets : Nat → Prop) : Action → Action → Prop
  | skip : Paired d targets .skip .skip
  | retire (is) : Paired d targets (.retire is) (.retire is)
  | enqueue {i q r fifo} : targets i → (∀ k ∈ keys q.charges, d k) → Related q r →
      Paired d targets (.enqueue i q fifo) (.enqueue i r fifo)

inductive Trace (d : Resource → Prop) (targets : Nat → Prop) : List Action → List Action → Prop
  | nil : Trace d targets [] []
  | cons {a b xs ys} : Paired d targets a b → Trace d targets xs ys →
      Trace d targets (a :: xs) (b :: ys)

variable {d : Resource → Prop} {targets : Nat → Prop} {s t : Store}
  {a b : Action} {xs ys : List Action}

theorem removed (i : Nat) (k : Resource) (rs : Rows) :
    entries (erase i rs) k = (entries rs k).filter (fun x => i != x.1) := by
  induction rs with
  | nil => rfl
  | cons row rs ih =>
    obtain ⟨j,h⟩ := row
    unfold entries erase at *
    cases e : h.lookup k <;> by_cases same : i = j <;>
      simp [same,select,e,ih] <;> simpa [same] using ih

theorem absent (i j : Nat) (rs : Rows) :
    j ∈ ids (erase i rs) ↔ j ∈ ids rs ∧ i ≠ j := by
  simp [ids,erase]

theorem released (same : Same d targets s t) (i : Nat) :
    Same d targets (release s i) (release t i) := by
  constructor
  · intro j target
    rw [QueueStore.remaining,QueueStore.remaining,absent,absent,same.1 j target]
  · intro k domain
    rw [QueueStore.remaining,QueueStore.remaining,removed,removed]
    exact (same.2 k domain).filter _

theorem retired (same : Same d targets s t) (is : List Nat) :
    Same d targets (clear s is) (clear t is) := by
  induction is generalizing s t with
  | nil => exact same
  | cons i is ih => exact ih (released same i)

theorem enqueued (same : Same d targets s t) (i : Nat) (h : Hold) :
    Same d targets (insert s i h) (insert t i h) := by
  constructor
  · intro j target
    exact List.mem_cons.trans ((or_congr_right (same.1 j target)).trans List.mem_cons.symm)
  · intro k domain
    have perm := same.2 k domain
    simp only [entries,QueueStore.insert,List.filterMap_cons]
    cases select k (i,h)
    · exact perm
    · exact perm.cons _

theorem decision (left : Valid s) (right : Valid t) (same : Same d targets s t)
    (pair : Paired d targets a b) :
    (step s a).2 = (step t b).2 ∧ Same d targets (step s a).1 (step t b).1 := by
  cases pair with
  | skip => exact ⟨rfl,same⟩
  | retire is => exact ⟨rfl,retired same is⟩
  | @enqueue i q r fifo target shared limits =>
    have equal := QueueVisibility.verdict left right (same.1 i target)
      (fun k mem => same.2 k (shared k mem)) limits
    simp only [step,reserve,equal,limits.1]
    cases QueueStore.accepts t i r
    · exact ⟨rfl,same⟩
    · cases fifo
      · exact ⟨rfl,released (enqueued same i r.charges) i⟩
      · exact ⟨rfl,enqueued same i r.charges⟩

theorem noninterference (left : Valid s) (right : Valid t) (same : Same d targets s t)
    (pair : Trace d targets xs ys) :
    (run s xs).2 = (run t ys).2 ∧ Same d targets (run s xs).1 (run t ys).1 := by
  induction pair generalizing s t with
  | nil => exact ⟨rfl,same⟩
  | cons h _ ih =>
    obtain ⟨head,next⟩ := decision left right same h
    obtain ⟨tail,final⟩ := ih (QueueLifecycle.preserves left _) (QueueLifecycle.preserves right _) next
    exact ⟨by rw [run,run]; simp only [head,tail],final⟩

theorem authority {n : Nat} {l : FeeLedger.Layout n} {m z : Ledger.State n}
    {r f : FeeFunding.Reserve n} {bill : FeeLimits.Bill}
    (same : ∀ x ∈ FeeDraft.components bill,
      let w := FeeFunding.slot l x.kind
      m.balance (l.index x.asset) w = z.balance (l.index x.asset) w ∧ r x.asset w = f x.asset w) :
    Related (QueueAuthority.account l m r bill) (QueueAuthority.account l z f bill) := by
  refine ⟨rfl,fun k mem => ?_⟩
  obtain ⟨x,used,rfl⟩ := QueueAuthority.only k mem
  rw [QueueAuthority.limits,QueueAuthority.limits,(same x used).1,(same x used).2]

end SoraSwap.QueuePrivacy
