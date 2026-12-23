/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueInterval
import SoraSwap.QueueFresh

/-! Distinct journals can contain the same ID. After the first sweep,
persistent committed membership prevents a new live hold for that ID.
This conclusion is for verified direct or program payments consuming
a queue hold. It does not classify out-of-queue transactions. -/
namespace SoraSwap.QueueRetired

open QueueSnapshot (Event Point Cut View action serial next)
open QueueGate (Step Run Machine observe)
open QueueOwnership (Good)
open QueueFresh (compatible equivalent)
open QueueLifecycle (Result clear)
open QueueRows (ids)
open QueueStore (Store Valid)
open QueueInterval (Interval)

variable {α : Type}

def excluded (p : Point α) (i : Nat) :=
  p.cut.value.committed i = true ∧ i ∉ ids p.fees.live

def retained (i : Nat) : Event α → Prop
  | .refresh v | .publish v _ => v.committed i = true
  | _ => True

variable {i : Nat} {p : Point α} {m t : Machine α}
  {es : List (Event α)} {ys : List Result} {e : Event α}

theorem missing {s : Store} (gone : i ∉ ids s.live) (js : List Nat) :
    i ∉ ids (clear s js).live := by
  unfold ids at gone ⊢
  rw [QueueCleanup.rows]
  exact fun h => gone ((List.filter_sublist.map Prod.fst).subset h)

theorem keeps (prior : excluded p i) (valid : Valid p.fees)
    (chain : retained i e) (use : equivalent p e) : excluded (serial p e).1 i := by
  cases e with
  | silent => exact prior
  | refresh => exact ⟨chain,prior.2⟩
  | publish _ js => exact ⟨chain,missing prior.2 js⟩
  | release j => exact ⟨prior.1,missing prior.2 [j]⟩
  | enqueue x r fifo =>
    have other : i ≠ x.id := by
      rintro rfl
      exact Bool.noConfusion (prior.1.symm.trans use.1)
    refine ⟨prior.1,?_⟩
    change i ∉ ids (QueueLifecycle.step p.fees (.enqueue x.id (x.price r.value) fifo)).1.live
    cases eq : QueueStore.reserve p.fees x.id (x.price r.value) with
    | none => simpa [QueueLifecycle.step,eq] using prior.2
    | some u =>
      have absent : i ∉ ids u.live := by
        rw [(QueueStore.posted valid eq).2]
        exact fun h => (List.mem_cons.mp h).elim other prior.2
      cases fifo
      · rw [QueueLifecycle.step,eq]
        exact missing absent [x.id]
      · rw [QueueLifecycle.step,eq]
        exact absent

theorem stays (ok : Good m) (run : Run m es ys t)
    (safe : compatible (observe m) es) (start : excluded (observe m) i)
    (chain : ∀ a ∈ es, retained i a) : excluded (observe t) i := by
  induction run with
  | nil => exact start
  | cons step _ ih =>
    rw [QueueFresh.compatible] at safe
    have preserved := keeps start (QueueOwnership.projection ok).1 (chain _ List.mem_cons_self) safe.1
    rw [QueueAtomic.one step ok] at safe preserved
    exact ih (QueueOwnership.holds step ok) safe.2 preserved
      (fun a mem => chain a (List.mem_cons_of_mem _ mem))

variable {n : Nat} {l : FeeLedger.Layout n} {ps : List SigningFiles.Bytes}
  {s u z : Store} {xs : List (QueueMixed.Entry n)} {b d : SponsorPayment.Store n}
  {c k : Cut α} {v : View α} {js : List Nat} {front : List (Event α)} {res : List Result}

theorem no_second_charge (span : Interval c v js s u front res)
    (listed : i ∈ js) (known : v.committed i = true)
    (later : Run ⟨.idle (next c v),u⟩ es ys ⟨.idle k,z⟩)
    (safe : compatible ⟨next c v,u⟩ es)
    (chain : ∀ a ∈ es, retained i a) (batch : QueueMixed.Batch l ps z b xs d) :
    i ∉ xs.map QueueMixed.id := by
  obtain ⟨valid,ready,_⟩ := QueueInterval.stable span
  have last := stays (QueueOwnership.initial ready valid) later safe
    ⟨known,QueueInterval.gone span listed⟩ chain
  exact fun mem => last.2 (QueueMixed.present batch _ mem)

theorem disjoint {pre : Cut (SponsorPayment.Store n)} {post : View (SponsorPayment.Store n)}
    {earlier : List (Event (SponsorPayment.Store n))} {first : List (QueueMixed.Entry n)}
    {after : List (Event (SponsorPayment.Store n))} {endCut : Cut (SponsorPayment.Store n)}
    (old : QueueInterval.Settlement l ps pre post js s u earlier res first)
    (posted : ∀ j ∈ js, post.committed j = true)
    (later : Run ⟨.idle (next pre post),u⟩ after ys ⟨.idle endCut,z⟩)
    (fenced : ∀ a ∈ after, QueueFresh.fenced a)
    (chain : ∀ j ∈ js, ∀ a ∈ after, retained j a)
    (new : QueueMixed.Batch l ps z endCut.value.world xs d) :
    ((first.map QueueMixed.id) ++ (xs.map QueueMixed.id)).Nodup := by
  obtain ⟨valid,ready,_⟩ := QueueInterval.stable old.span
  have safe := (QueueFresh.isolated later (QueueOwnership.initial ready valid) trivial fenced).1
  refine List.nodup_append.mpr ⟨QueueMixed.distinct old.batch,QueueMixed.distinct new,?_⟩
  intro j mem
  have recorded := old.includes j mem
  rintro _ inside rfl
  exact no_second_charge old.span recorded (posted j recorded) later safe (chain j recorded) new inside

end SoraSwap.QueueRetired
