/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueStore

/-! Serialized fee-store lifecycle. A prior eviction is its own removal.
A successful fee check is provisional until pending order insertion.
Published hashes may be swept again by pending-row cleanup. -/
namespace SoraSwap.QueueLifecycle

open QueueRows (Resource ids keys erase total cost)
open QueueStore (Store Quote Valid accepts reserve release)

inductive Action where
  | enqueue (id : Nat) (quote : Quote) (fifo : Bool)
  | retire (hashes : List Nat)
  | skip

inductive Result where
  | queued | refused | conflict | retired | skipped
  deriving DecidableEq

def clear (s : Store) (is : List Nat) := is.foldl release s

def step (s : Store) : Action → Store × Result
  | .enqueue i q fifo =>
    match reserve s i q with
    | none => (s,.refused)
    | some u => if fifo then (u,.queued) else (release u i,.conflict)
  | .retire is => (clear s is,.retired)
  | .skip => (s,.skipped)

def run (s : Store) : List Action → Store × List Result
  | [] => (s,[])
  | x :: xs =>
    let first := step s x
    let more := run first.1 xs
    (more.1,first.2 :: more.2)

def Bounds (cap : Resource → Nat) (s : Store) :=
  ∀ k, total s.live k ≤ cap k

def Within (cap : Resource → Nat) : Action → Prop
  | .enqueue _ q _ => ∀ k ∈ keys q.charges, q.limit k ≤ cap k
  | _ => True

variable {s t : Store} {i : Nat} {q : Quote} {fifo : Bool} {is : List Nat}
  {a : Action} {xs : List Action} {cap : Resource → Nat}

theorem decreases (valid : Valid s) (i : Nat) (k : Resource) :
    total (release s i).live k ≤ total s.live k := by
  cases hit : s.live.lookup i with
  | none => rw [QueueStore.absent (QueueRows.miss.mp hit)]; exact Nat.le_refl _
  | some h =>
    have eq := (QueueStore.returned valid hit k).1
    omega

theorem sweep (valid : Valid s) (is : List Nat) :
    Valid (clear s is) ∧
    (∀ k, total (clear s is).live k ≤ total s.live k) ∧
    (∀ x, x ∈ (clear s is).live ↔ x ∈ s.live ∧ x.1 ∉ is) := by
  induction is generalizing s with
  | nil => simp [clear,valid]
  | cons i is ih =>
    obtain ⟨good,less,left⟩ := ih (QueueStore.released valid i)
    refine ⟨good,fun k => Nat.le_trans (less k) (decreases valid i k),fun x => ?_⟩
    change x ∈ (clear (release s i) is).live ↔ _
    rw [left,QueueStore.remaining]
    simp [erase,and_assoc,eq_comm (a := i)]

theorem enqueue (valid : Valid s) :
    step s (.enqueue i q fifo) = (t,.queued) ↔
    fifo ∧ QueueStore.Admissible s.live i q ∧ QueueStore.insert s i q.charges = t := by
  rw [← QueueStore.exact valid,step]
  cases reserve s i q <;> cases fifo <;> simp

theorem failed (valid : Valid s)
    (fail : (step s (.enqueue i q fifo)).2 ≠ .queued) :
    let after := (step s (.enqueue i q fifo)).1
    Valid after ∧ after.live = s.live ∧ ∀ j x, accepts after j x = accepts s j x := by
  cases ok : reserve s i q with
  | none => simp [step,ok,valid]
  | some u =>
    cases fifo with
    | false => simpa [step,ok] using QueueStore.rollback valid ok
    | true => simp [step,ok] at fail

theorem preserves (valid : Valid s) (a : Action) : Valid (step s a).1 := by
  cases a with
  | skip => exact valid
  | retire is => exact (sweep valid is).1
  | enqueue i q fifo =>
    cases ok : reserve s i q with
    | none => simpa [step,ok]
    | some u =>
      have good := (QueueStore.posted valid ok).1
      cases fifo
      · simpa [step,ok] using QueueStore.released good i
      · simpa [step,ok]

theorem bounded (valid : Valid s) (start : Bounds cap s) (within : Within cap a) :
    Bounds cap (step s a).1 := by
  intro k
  cases a with
  | skip => exact start k
  | retire is => exact Nat.le_trans ((sweep valid is).2.1 k) (start k)
  | enqueue i q fifo =>
    by_cases eq : (step s (.enqueue i q fifo)).2 = .queued
    · have post := (enqueue valid).mp
        (show step s (.enqueue i q fifo) = ((step s (.enqueue i q fifo)).1,.queued) by rw [← eq])
      have ok := (QueueStore.exact valid).mpr post.2
      by_cases mem : k ∈ keys q.charges
      · exact Nat.le_trans (QueueStore.bounded valid ok mem).2 (within k mem)
      · rw [(QueueStore.accounted valid ok k).1,QueueRows.absent mem,Nat.add_zero]
        exact start k
    · rw [(failed valid eq).2.1]
      exact start k

theorem history (valid : Valid s) (xs : List Action) :
    Valid (run s xs).1 ∧ (run s xs).2.length = xs.length := by
  induction xs generalizing s with
  | nil => exact ⟨valid,rfl⟩
  | cons x xs ih =>
    obtain ⟨endState,size⟩ := ih (preserves valid x)
    exact ⟨endState,congrArg Nat.succ size⟩

theorem everyPrefix (valid : Valid s) (start : Bounds cap s)
    (within : ∀ x ∈ xs, Within cap x) (front back : List Action)
    (split : xs = front ++ back) : Bounds cap (run s front).1 := by
  subst xs
  induction front generalizing s with
  | nil => exact start
  | cons x xs ih =>
    exact ih (preserves valid x) (bounded valid start (within _ (by simp)))
      (fun y mem => within y (by simp [mem]))

end SoraSwap.QueueLifecycle
