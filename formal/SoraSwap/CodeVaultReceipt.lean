/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeVaultFootprint
import SoraSwap.CodeVaultCommit

/-!
Observe the symbolic trace and concrete host publications even on
failed guards. Expose the proposed ledger packet list separately from
the admission bit. No claim of confidentiality for on-chain records.
-/
namespace SoraSwap.CodeVaultReceipt
open CodeVaultMachine (Result Cell Event interpret Path)
open CodeVaultSelect (Encoding select Accurate)
open CodeVaultIndex (Book)
open CodeVaultBatch (preview ops proposed)
open CodeVaultDecode (queue)
open CodePolicy (Loaded)
open VaultExecution (Call)
open Vault (Config)

variable {n m : Nat}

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
  payments : List (Ledger.Op n)

def resolve (c : Config n) (b : Book n m) (a : Fin n) (op : Call m) :
    Cell → Option (Item n)
  | .authority => some (.account a)
  | .field 18 => some (.account c.custody)
  | .field 7 => do
    let .claim id := op | none
    return .account (← b.state.request id).owner
  | .field 14 => do
    let .claim id := op | none
    return .quantity (← b.state.request id).amount
  | .field 16 => some (.asset c.underlying)
  | .field 32 => some (.asset c.share)
  | .qty =>
    match op with
    | .deposit q | .request _ q => some (.quantity q)
    | _ => none
  | .raw 0 => some (.scope 0)
  | .lit 2 => some (.table 2)
  | _ => none

def values (r : Result) := r.log.filterMap fun e => match e with
  | .publish v => some v
  | _ => none

def report (f : CodeImage.File) (z : Encoding) (c : Config n) (b : Book n m) (a : Fin n)
    (op : Call m) : Option (Receipt n) := do
  let r ← interpret f (select z c b.state a op)
  let items ← (values r).mapM (resolve c b a op)
  return ⟨r,items,ops (preview f z c b a op)⟩

def observe (f : CodeImage.File) (z : Encoding) (c : Config n) (auth : Ledger.Admit n)
    (b : Book n m) (a : Fin n) (op : Call m) :=
  (report f z c b a op,(CodeVaultCommit.execute f z c auth b a op).isSome)

variable {x : Loaded} {z : Encoding} {c : Config n} {b : Book n m} {a : Fin n} {op : Call m}

theorem resolved {v : Cell}
    (pub : Event.publish v ∈ (CodeVaultSpec.spec (select z c b.state a op)).log) :
    ∃ item, resolve c b a op v = some item := by
  have bounded := Bool.and_eq_true_iff.mp (List.all_eq_true.mp CodeVaultFootprint.inspected
    _ (CodeVaultSpec.exhaustive (select z c b.state a op)))
  have mem := List.all_eq_true.mp bounded.1 _ pub
  simp only [CodeVaultFootprint.allowed,CodeVaultSelect.entrypoint,List.contains_iff_mem] at mem
  cases op with
  | deposit q =>
    simp [CodeVaultSelect.action,CodeVaultFootprint.published] at mem
    rcases mem with h|h|h|h|h|h|h <;> subst v <;> exact ⟨_,rfl⟩
  | request id q =>
    simp [CodeVaultSelect.action,CodeVaultFootprint.published] at mem
    rcases mem with h|h|h|h|h <;> subst v <;> exact ⟨_,rfl⟩
  | claim id =>
    cases found : b.state.request id with
    | none =>
      simp [select,CodeVaultSelect.claim,found,CodeVaultSpec.spec,CodeVaultSpec.abort,
        CodeVaultSpec.claim,CodeVaultSpec.key] at pub
      subst v
      exact ⟨_,rfl⟩
    | some r =>
      simp [CodeVaultSelect.action,CodeVaultFootprint.published] at mem
      rcases mem with h|h|h|h|h|h|h <;> subst v <;> simp [resolve,found]

private theorem resolveAll {α β : Type} (xs : List α) (f : α → Option β)
    (each : ∀ x ∈ xs, ∃ y, f x = some y) : ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons h t ih =>
    obtain ⟨y,hy⟩ := each h (by simp)
    obtain ⟨ys,hys⟩ := ih fun x mem => each x (by simp [mem])
    exact ⟨y::ys,by simp [hy,hys]⟩

theorem captured (ok : CodeVaultImage.Checked x) (layout : Accurate z c b.state) :
    let r := CodeVaultSpec.spec (select z c b.state a op)
    ∃ items, (values r).mapM (resolve c b a op) = some items ∧
      report x.file z c b a op = some ⟨r,items,VaultJournal.queue c b.state a op⟩ := by
  intro r
  have all : ∀ v ∈ values r, ∃ item, resolve c b a op v = some item := by
    intro v mem
    obtain ⟨e,hit,eq⟩ := List.mem_filterMap.mp mem
    cases e <;> simp at eq
    subst v
    exact resolved hit
  obtain ⟨items,read⟩ := resolveAll _ _ all
  refine ⟨items,read,?_⟩
  rw [report,CodeVaultTrace.image ok,proposed ok layout]
  simp [r] at read
  simp [read,r]

end SoraSwap.CodeVaultReceipt
