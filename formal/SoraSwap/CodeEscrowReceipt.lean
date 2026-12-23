/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEscrowFootprint
import SoraSwap.SigningFiles

/-!
Interpret publications in order, including failures and the entire
trigger JSON passed to the host. The ledger can still deny a proposal.
-/
namespace SoraSwap.CodeEscrowReceipt
open CodeEscrowMachine (Result Cell Event Path)
open CodeEscrowSelect (Frame select)
open CodeEscrowDecode (Proposal inspect preview asset quantity)
open CodeEscrowGuards (account)
open CodeEscrowSpec (spec)
open CodePolicy (Loaded)
open SigningFiles (Bytes)

variable {n : Nat}

inductive Item (n : Nat) where
  | account (id : Fin n)
  | asset (id : Ledger.Asset)
  | quantity (amount : Nat)
  | scope (value : Nat)
  | table (index : Nat)
  | json (raw : Bytes)
  deriving DecidableEq

structure Receipt (n : Nat) where
  trace : Result
  publications : List (Item n)
  proposal : Option (List (Ledger.Op n) × Option Nat)

def effects (p : Option (Proposal n)) := p.map fun u => (u.op.toList,u.result)

def resolve (f : Frame n) (event : Bytes) (v : Cell) : Option (Item n) :=
  match v with
  | .raw 0 => some (.scope 0)
  | .lit i => some (.table i)
  | .json => some (.json event)
  | _ => (account f v).map Item.account <|> (asset f v).map Item.asset <|>
      (quantity f v).map Item.quantity

def values (r : Result) := r.log.filterMap fun e => match e with
  | .publish v => some v
  | _ => none

def report (file : CodeImage.File) (f : Frame n) (event : Bytes) : Option (Receipt n) := do
  let r ← inspect file f
  let items ← (values r).mapM (resolve f event)
  return ⟨r,items,effects (preview file f)⟩

def usesRow : Path → Bool
  | .take .. | .wrong .. | .cancel .. | .refund .. => true
  | _ => false

def independent : List Cell :=
  [.raw 0,.lit 10,.lit 31,.lit 32,.lit 33,.json,.asset,.qty,.authority,.field 22]

set_option maxRecDepth 16384 in
theorem checked : CodeEscrowSpec.paths.all (fun p =>
    usesRow p || (values (spec p)).all independent.contains) = true := by decide +kernel

variable {x : Loaded} {f : Frame n} {event : Bytes}

theorem resolved {v : Cell}
    (pub : Event.publish v ∈ (spec (select f)).log) :
    ∃ item, resolve f event v = some item := by
  cases row : f.row with
  | none =>
    have absent : usesRow (select f) = false := by
      cases h : f.method <;> cases ev : f.eventCode <;>
        simp only [select,h,ev,CodeEscrowSelect.take,CodeEscrowSelect.cancel,
          CodeEscrowSelect.refund,row] <;> first | rfl | (split <;> rfl)
    have bound := List.all_eq_true.mp checked _ (CodeEscrowSpec.exhaustive (select f))
    rw [absent,Bool.false_or] at bound
    have mem := List.all_eq_true.mp bound v (List.mem_filterMap.mpr ⟨_,pub,rfl⟩)
    simp [independent] at mem
    repeat' first | (obtain rfl|mem := mem) | (subst v) | exact ⟨_,rfl⟩
  | some r =>
    have bounded := Bool.and_eq_true_iff.mp (List.all_eq_true.mp CodeEscrowFootprint.inspected
      _ (CodeEscrowSpec.exhaustive (select f)))
    have mem := List.all_eq_true.mp (Bool.and_eq_true_iff.mp bounded.1).1 _ pub
    simp only [CodeEscrowFootprint.allowed,CodeEscrowSelect.entry,List.contains_iff_mem] at mem
    cases h : f.method <;> simp [h,CodeEscrowFootprint.published] at mem <;>
      repeat' first | (obtain rfl|mem := mem) | (subst v) | exact ⟨_,rfl⟩ |
        (solve | simp [resolve,account,asset,quantity,row])

private theorem resolveAll {α β : Type} (xs : List α) (f : α → Option β)
    (each : ∀ x ∈ xs, ∃ y, f x = some y) : ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons h t ih =>
    obtain ⟨y,hy⟩ := each h (by simp)
    obtain ⟨ys,hys⟩ := ih fun x mem => each x (by simp [mem])
    exact ⟨y::ys,by simp [hy,hys]⟩

theorem captured (ok : CodeEscrowImage.Checked x) (f : Frame n) (event : Bytes) :
    let r := spec (select f)
    ∃ items, (values r).mapM (resolve f event) = some items ∧
      report x.file f event = some ⟨r,items,effects (CodeEscrowPlan.plan f)⟩ := by
  intro r
  have all : ∀ v ∈ values r, ∃ item, resolve f event v = some item := by
    intro v mem
    obtain ⟨e,hit,eq⟩ := List.mem_filterMap.mp mem
    cases e <;> simp at eq
    subst v
    exact resolved hit
  obtain ⟨items,read⟩ := resolveAll _ _ all
  refine ⟨items,read,?_⟩
  rw [report,inspect,CodeEscrowGuards.actual ok,CodeEscrowPlan.proposed ok]
  unfold r at read
  simp [read,r]

end SoraSwap.CodeEscrowReceipt
