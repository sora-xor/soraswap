/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginMask
import SoraSwap.CodeMarginCommit

/-! The host transcript including pre-abort publications. -/
namespace SoraSwap.CodeMarginReceipt
open CodeMarginMachine (Result Cell Event)
open CodeMarginSelect (Frame select)
open CodeMarginExecution (dry)
open CodeMarginRuntime (inspect preview)
open CodeMarginSpec (spec)
open CodeMarginPublic (resolve values resolved Receipt effects)
open CodePolicy (Loaded)

variable {n : Nat} {x : Loaded}

def report (file : CodeImage.File) (f : Frame n) : Option (Receipt n) := do
  let r ← inspect file f
  let items ← (values r).mapM (resolve f)
  return ⟨r,items,effects (preview file f)⟩

private theorem resolveAll {α β : Type} (xs : List α) (f : α → Option β)
    (each : ∀ x ∈ xs, ∃ y, f x = some y) : ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons h t ih =>
    obtain ⟨y,hy⟩ := each h (by simp)
    obtain ⟨ys,hys⟩ := ih fun x mem => each x (by simp [mem])
    exact ⟨y::ys,by simp [hy,hys]⟩

theorem captured (ok : CodeMarginImage.Checked x) (f : Frame n) :
    let r := spec (select f)
    ∃ items, (values r).mapM (resolve f) = some items ∧
      report x.file f = some ⟨r,items,effects (dry f)⟩ := by
  intro r
  have all : ∀ v ∈ values r, ∃ item, resolve f v = some item := by
    intro v mem
    obtain ⟨e,hit,eq⟩ := List.mem_filterMap.mp mem
    cases e <;> simp at eq
    subst v
    exact resolved hit
  obtain ⟨items,read⟩ := resolveAll _ _ all
  refine ⟨items,read,?_⟩
  rw [report,CodeMarginRuntime.actual ok,CodeMarginRuntime.planned ok]
  unfold r at read
  simp [read,r]

end SoraSwap.CodeMarginReceipt
