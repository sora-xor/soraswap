/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueSettlement

/-! Reconcile the publication of verified fees with the batch release
of their original queue holds. The store may contain other transactions.
The induction uses a logical release per row under a single fence. -/
namespace SoraSwap.QueuePublication

open SigningFiles (Bytes)
open QueueRows (Resource total)
open QueueStore (Store Valid release)
open QueueLifecycle (clear)
open QueueSettlement (Linked used)
open SponsorHistory (Row Verified byProgram counted)
open FeeLedger (Layout)

variable {n : Nat}

inductive Batch (l : Layout n) (ps : List Bytes) :
    Store → SponsorPayment.Store n → List (Nat × Row n) → SponsorPayment.Store n → Prop
  | nil (s b) : Batch l ps s b [] b
  | cons {s b mid c i x xs} :
      Linked s i x → Verified l ps b x mid →
      Batch l ps (release s i) mid xs c → Batch l ps s b ((i,x) :: xs) c

def publish (s : Store) (xs : List (Nat × Row n)) := clear s (xs.map Prod.fst)

variable {l : Layout n} {ps : List Bytes} {b c : SponsorPayment.Store n}
  {s : Store} {xs : List (Nat × Row n)}

theorem posted (ok : Batch l ps s b xs c) :
    SponsorHistory.History l ps b (xs.map Prod.snd) c := by
  induction ok with
  | nil => exact .nil _
  | cons _ h _ ih => exact .cons h ih

theorem present (ok : Batch l ps s b xs c) {i : Nat} (mem : i ∈ xs.map Prod.fst) :
    i ∈ QueueRows.ids s.live := by
  induction ok with
  | nil => contradiction
  | @cons s b mid c j x xs held _ _ ih =>
    rcases List.mem_cons.mp mem with same | rest
    · subst i
      apply Classical.byContradiction
      intro gone
      unfold Linked at held
      rw [QueueRows.miss.mpr gone] at held
      contradiction
    · have inside := ih rest
      rw [QueueStore.remaining] at inside
      exact (List.filter_sublist.map Prod.fst).subset inside

theorem distinct (ok : Batch l ps s b xs c) : (xs.map Prod.fst).Nodup := by
  induction ok with
  | nil => simp
  | cons _ _ tail ih =>
    refine List.nodup_cons.mpr ⟨fun mem => ?_,ih⟩
    have inside := present tail mem
    rw [QueueStore.remaining] at inside
    exact QueueRows.erased _ _ inside

theorem covered (ok : Batch l ps s b xs c) (valid : Valid s) (k : Resource) :
    total (publish s xs).live k + ((xs.map Prod.snd).map (fun x => used x k)).sum ≤
      total s.live k := by
  induction ok with
  | nil => simp [publish,clear]
  | @cons s b mid c i x xs held verified _ ih =>
    have first := QueueSettlement.consumed verified valid held k
    have rest := ih (QueueStore.released valid i)
    change total (publish (release s i) xs).live k +
        (used x k + ((xs.map Prod.snd).map (fun x => used x k)).sum) ≤ _
    omega

theorem residual (ok : Batch l ps s b xs c) (valid : Valid s) (p a : Bytes)
    (w : SponsorCapacity.Window) :
    total (publish s xs).live (.vault p a) + (b.book p a).vault ≤
      total s.live (.vault p a) + (c.book p a).vault ∧
    total (publish s xs).live (.window p a w) + (c.book p a).spent w ≤
      total s.live (.window p a w) + (b.book p a).spent w := by
  have cash := covered ok valid (.vault p a)
  have window := covered ok valid (.window p a w)
  change total _ _ + ((xs.map Prod.snd).map (byProgram p a)).sum ≤ total _ _ at cash
  change total _ _ + ((xs.map Prod.snd).map (counted p a w)).sum ≤ total _ _ at window
  obtain ⟨outgoing,spent,_⟩ := SponsorHistory.totals (posted ok) p a w
  omega

theorem protected_limits (ok : Batch l ps s b xs c) (valid : Valid s) {p a : Bytes}
    {w : SponsorCapacity.Window} {floor cap : Nat}
    (vault : total s.live (.vault p a) + floor ≤ (b.book p a).vault)
    (window : total s.live (.window p a w) + (b.book p a).spent w ≤ cap) :
    total (publish s xs).live (.vault p a) + floor ≤ (c.book p a).vault ∧
    total (publish s xs).live (.window p a w) + (c.book p a).spent w ≤ cap := by
  obtain ⟨cash,usage⟩ := residual ok valid p a w
  omega

theorem cleanup (valid : Valid s) (xs : List (Nat × Row n)) (more : List Nat)
    (k : Resource) :
    Valid (clear (publish s xs) more) ∧
    total (clear (publish s xs) more).live k ≤ total (publish s xs).live k ∧
    ∀ x, x ∈ (clear (publish s xs) more).live ↔
      x ∈ s.live ∧ x.1 ∉ xs.map Prod.fst ∧ x.1 ∉ more := by
  obtain ⟨start,_,first⟩ := QueueLifecycle.sweep valid (xs.map Prod.fst)
  obtain ⟨good,le,second⟩ := QueueLifecycle.sweep start more
  exact ⟨good,le k,fun x => by rw [publish,second,first,and_assoc]⟩

end SoraSwap.QueuePublication
