/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorFootprint

/-!
Interpret publications in order, including failures. An owner check
on a rejected claim can already have published the recorded owner to the host.
-/
namespace SoraSwap.CodeOperatorReceipt
open CodeOperatorMachine (Result Cell Event)
open CodeOperatorSelect (Frame select)
open CodeOperatorExecution (Proposal dry)
open CodeOperatorRuntime (inspect preview)
open CodeOperatorSpec (spec)
open CodePolicy (Loaded)

variable {n : Nat}

inductive Item (n : Nat) where
  | account (id : Fin n)
  | asset (id : Ledger.Asset)
  | quantity (amount : Nat)
  | scope (value : Nat)
  | table (index : Nat)
  deriving DecidableEq

structure Receipt (n : Nat) where
  trace : Result
  publications : List (Item n)
  proposal : Option (OperatorExecution.Flow n × Option Nat)

def effects (p : Option (Proposal n)) := p.map fun q => (q.flow,q.amount)

def resolve (f : Frame n) (v : Cell) : Option (Item n) :=
  match v with
  | .raw 0 => some (.scope 0)
  | .lit 2 => some (.table 2)
  | .field (.key 12 _) => f.row.map fun r => .account r.terms.owner
  | .field (.key 13 _) => f.row.map fun r => .asset r.terms.bond
  | .field (.key 14 _) => f.row.map fun r => .account r.terms.bondVault
  | .field (.key 4 _) => f.row.map fun r => .asset r.terms.fee
  | .field (.key 6 _) => f.row.map fun r => .account r.terms.feeVault
  | .field (.key 9 _) => f.row.map fun r => .quantity r.funds.fees
  | .field (.key 29 _) => f.row.map fun r => .quantity r.funds.pending
  | .qty => some (.quantity f.qty)
  | .authority => some (.account f.actor)
  | _ => none

def values (r : Result) := r.log.filterMap fun e => match e with
  | .publish v => some v
  | _ => none

def report (file : CodeImage.File) (f : Frame n) : Option (Receipt n) := do
  let r ← inspect file f
  let items ← (values r).mapM (resolve f)
  return ⟨r,items,effects (preview file f)⟩

variable {x : Loaded} {f : Frame n}

theorem resolved {v : Cell} (pub : Event.publish v ∈ (spec (select f)).log) :
    ∃ item, resolve f v = some item := by
  have bounded := Bool.and_eq_true_iff.mp (List.all_eq_true.mp CodeOperatorFootprint.inspected
    _ (CodeOperatorSpec.exhaustive (select f)))
  have mem := List.all_eq_true.mp (Bool.and_eq_true_iff.mp bounded.1).1 _ pub
  simp only [CodeOperatorFootprint.allowed,CodeOperatorSelect.entry,List.contains_iff_mem] at mem
  cases row : f.row with
  | none =>
    cases h : f.method <;> simp [h,CodeOperatorFootprint.published] at mem
    all_goals first | (subst v; exact ⟨_,rfl⟩) | skip
    all_goals
      simp [select,h,row,CodeOperatorSelect.bond,CodeOperatorSelect.accrual,CodeOperatorSelect.claim,
        CodeOperatorSelect.heartbeat,CodeOperatorSelect.request,CodeOperatorSelect.withdraw,spec,
        CodeOperatorSpec.accrue,CodeOperatorSpec.bond,CodeOperatorSpec.heartbeat,CodeOperatorSpec.claim,
        CodeOperatorSpec.withdraw,CodeOperatorSpec.request,CodeOperatorSpec.abort,CodeOperatorSpec.get] at pub
      subst v
      exact ⟨_,rfl⟩
  | some r =>
    cases h : f.method <;> simp [h,CodeOperatorFootprint.published] at mem <;>
      repeat' first | (obtain rfl|mem := mem) | (subst v) | exact ⟨_,rfl⟩ |
        (solve | simp [resolve,CodeOperatorSpec.value,CodeOperatorSpec.key,row])

private theorem resolveAll {α β : Type} (xs : List α) (f : α → Option β)
    (each : ∀ x ∈ xs, ∃ y, f x = some y) : ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons h t ih =>
    obtain ⟨y,hy⟩ := each h (by simp)
    obtain ⟨ys,hys⟩ := ih fun x mem => each x (by simp [mem])
    exact ⟨y::ys,by simp [hy,hys]⟩

theorem captured (ok : CodeOperatorImage.Checked x) (f : Frame n) :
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
  rw [report,CodeOperatorRuntime.actual ok,CodeOperatorRuntime.planned ok]
  unfold r at read
  simp [read,r]

end SoraSwap.CodeOperatorReceipt
