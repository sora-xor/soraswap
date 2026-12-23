/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeReferralFootprint

/-!
Interpret publications in order, including failures. An owner check
on a rejected claim can already have published the recorded owner to the host.
-/
namespace SoraSwap.CodeReferralReceipt
open CodeReferralMachine (Result Cell Event)
open CodeReferralSelect (Frame select)
open CodeReferralExecution (Proposal preview)
open CodeReferralDecode (inspect)
open CodeReferralSpec (spec)
open CodePolicy (Loaded)

variable {n m : Nat}

inductive Item (n m : Nat) where
  | member (id : Fin m)
  | account (id : Fin n)
  | asset (id : Ledger.Asset)
  | quantity (amount : Nat)
  | scope (value : Nat)
  | table (index : Nat)
  | integer (value : Nat)
  deriving DecidableEq

structure Receipt (n m : Nat) where
  trace : Result
  publications : List (Item n m)
  proposal : Option (List (Ledger.Op n))

def effects (p : Option (Proposal n m)) := p.map (·.op.toList)

def resolve (f : Frame n m) (v : Cell) : Option (Item n m) :=
  match v with
  | .raw 0 => some (.scope 0)
  | .lit 2 => some (.table 2)
  | .member => some (.member f.member)
  | .parent => some (.member f.parent)
  | .field (.lit 3) => some (.asset f.config.asset)
  | .field (.lit 6) => some (.account f.config.treasury)
  | .field (.lit 11) => some (.integer f.config.direct)
  | .field (.key 20 (.encoded 9 .member)) => f.row.owner.map Item.account
  | .field (.key 17 (.encoded 9 .member)) => some (.quantity f.row.pending)
  | .qty => some (.quantity f.qty)
  | .authority => some (.account f.actor)
  | _ => none

def values (r : Result) := r.log.filterMap fun e => match e with
  | .publish v => some v
  | _ => none

def report (file : CodeImage.File) (f : Frame n m) : Option (Receipt n m) := do
  let r ← inspect file f
  let items ← (values r).mapM (resolve f)
  return ⟨r,items,effects (preview file f)⟩

variable {x : Loaded} {f : Frame n m}

theorem resolved {v : Cell} (pub : Event.publish v ∈ (spec (select f)).log) :
    ∃ item, resolve f v = some item := by
  have bounded := Bool.and_eq_true_iff.mp (List.all_eq_true.mp CodeReferralFootprint.inspected
    _ (CodeReferralSpec.exhaustive (select f)))
  have mem := List.all_eq_true.mp (Bool.and_eq_true_iff.mp bounded.1).1 _ pub
  simp only [CodeReferralFootprint.allowed,CodeReferralSelect.entry,List.contains_iff_mem] at mem
  cases h : f.method <;> simp [h,CodeReferralFootprint.published] at mem <;>
    repeat' first | (obtain rfl|mem := mem) | (subst v) | exact ⟨_,rfl⟩
  cases row : f.row.owner with
  | none =>
    simp [select,h,CodeReferralSelect.claim,row,spec,CodeReferralSpec.claim,
      CodeReferralSpec.abort,CodeReferralSpec.existing,CodeReferralSpec.value] at pub
  | some a =>
    exact ⟨.account a,show f.row.owner.map Item.account = some (.account a) by rw [row]; rfl⟩

private theorem resolveAll {α β : Type} (xs : List α) (f : α → Option β)
    (each : ∀ x ∈ xs, ∃ y, f x = some y) : ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons h t ih =>
    obtain ⟨y,hy⟩ := each h (by simp)
    obtain ⟨ys,hys⟩ := ih fun x mem => each x (by simp [mem])
    exact ⟨y::ys,by simp [hy,hys]⟩

theorem captured (ok : CodeReferralImage.Checked x) (f : Frame n m) :
    let r := spec (select f)
    ∃ items, (values r).mapM (resolve f) = some items ∧
      report x.file f = some ⟨r,items,effects (CodeReferralPlan.plan f)⟩ := by
  intro r
  have all : ∀ v ∈ values r, ∃ item, resolve f v = some item := by
    intro v mem
    obtain ⟨e,hit,eq⟩ := List.mem_filterMap.mp mem
    cases e <;> simp at eq
    subst v
    exact resolved hit
  obtain ⟨items,read⟩ := resolveAll _ _ all
  refine ⟨items,read,?_⟩
  rw [report,CodeReferralDecode.actual ok,CodeReferralPlan.proposed ok]
  unfold r at read
  simp [read,r]

end SoraSwap.CodeReferralReceipt
