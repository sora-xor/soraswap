/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentFootprint

/-!
Interpret publications in order, including failures. A packet may
reach the host even when a later guard prevents the whole proposal.
-/
namespace SoraSwap.CodeIntentReceipt
open CodeIntentMachine (Result Cell Event Path)
open CodeIntentSelect (Frame select stored)
open CodeIntentExecution (Proposal inspect preview)
open CodeIntentGuards (account asset quantity)
open CodeIntentSpec (spec)
open CodePolicy (Loaded)

variable {n : Nat}

inductive Item (n : Nat) where
  | account (id : Fin n)
  | asset (id : Ledger.Asset)
  | quantity (amount : Nat)
  | scope (value : Nat)
  | table (index : Nat)
  | integer (value : Nat)
  deriving DecidableEq

structure Receipt (n : Nat) where
  trace : Result
  publications : List (Item n)
  proposal : Option (List (Ledger.Op n))

def effects (p : Option (Proposal n)) := p.map (·.ops)

def resolve (f : Frame n) (v : Cell) : Option (Item n) :=
  match v with
  | .raw 0 => some (.scope 0)
  | .lit i => some (.table i)
  | .field 7 => f.row.map fun r => .integer (stored r).bps
  | _ => (account f v).map Item.account <|> (asset f v).map Item.asset <|>
      (quantity f v).map Item.quantity

def values (r : Result) := r.log.filterMap fun e => match e with
  | .publish v => some v
  | _ => none

def report (file : CodeImage.File) (f : Frame n) : Option (Receipt n) := do
  let r ← inspect file f
  let items ← (values r).mapM (resolve f)
  return ⟨r,items,effects (preview file f)⟩

def usesRow : Path → Bool
  | .gap _ .maker => false
  | .gap .. | .fill .. | .cancel .. => true
  | _ => false

def independent : List Cell :=
  [.raw 0,.lit 3,.vault,.treasury,.input,.output,.qty,.authority,.field 15]

set_option maxRecDepth 32768 in
theorem checked : CodeIntentSpec.paths.all (fun p =>
    usesRow p || (values (spec p)).all independent.contains) = true := by decide +kernel

variable {x : Loaded} {f : Frame n}

theorem resolved {v : Cell}
    (pub : Event.publish v ∈ (spec (select f)).log) :
    ∃ item, resolve f v = some item := by
  cases row : f.row with
  | none =>
    have absent : usesRow (select f) = false := by
      cases h : f.method <;>
        simp only [select,h,CodeIntentSelect.fill,CodeIntentSelect.cancel,row] <;> rfl
    have bound := List.all_eq_true.mp checked _ (CodeIntentSpec.exhaustive (select f))
    rw [absent,Bool.false_or] at bound
    have mem := List.all_eq_true.mp bound v (List.mem_filterMap.mpr ⟨_,pub,rfl⟩)
    simp [independent] at mem
    repeat' first | (obtain rfl|mem := mem) | (subst v) | exact ⟨_,rfl⟩
  | some r =>
    have bounded := Bool.and_eq_true_iff.mp (List.all_eq_true.mp CodeIntentFootprint.inspected
      _ (CodeIntentSpec.exhaustive (select f)))
    have mem := List.all_eq_true.mp (Bool.and_eq_true_iff.mp bounded.1).1 _ pub
    simp only [CodeIntentFootprint.allowed,CodeIntentSelect.entry,List.contains_iff_mem] at mem
    cases h : f.method <;> simp [h,CodeIntentFootprint.published] at mem <;>
      repeat' first | (obtain rfl|mem := mem) | (subst v) | exact ⟨_,rfl⟩ |
        (solve | simp [resolve,account,asset,quantity,row,CodeIntentSpec.net,CodeIntentSpec.fee])

private theorem resolveAll {α β : Type} (xs : List α) (f : α → Option β)
    (each : ∀ x ∈ xs, ∃ y, f x = some y) : ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons h t ih =>
    obtain ⟨y,hy⟩ := each h (by simp)
    obtain ⟨ys,hys⟩ := ih fun x mem => each x (by simp [mem])
    exact ⟨y::ys,by simp [hy,hys]⟩

theorem captured (ok : CodeIntentImage.Checked x) (f : Frame n) :
    let r := spec (select f)
    ∃ items, (values r).mapM (resolve f) = some items ∧
      report x.file f = some ⟨r,items,effects (CodeIntentPlan.plan f)⟩ := by
  intro r
  have all : ∀ v ∈ values r, ∃ item, resolve f v = some item := by
    intro v mem
    obtain ⟨e,hit,eq⟩ := List.mem_filterMap.mp mem
    cases e <;> simp at eq
    subst v
    exact resolved hit
  obtain ⟨items,read⟩ := resolveAll _ _ all
  refine ⟨items,read,?_⟩
  rw [report,inspect,CodeIntentExecution.actual ok,CodeIntentPlan.proposed ok]
  unfold r at read
  simp [read,r]

end SoraSwap.CodeIntentReceipt
