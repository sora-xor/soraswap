/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaFootprint
import SoraSwap.CodeRwaCommit

/-!
Observe the symbolic trace and concrete host publications even on
failed guards. Expose the proposed ledger packet list separately from
the admission bit. No claim of confidentiality for on-chain records.
-/
namespace SoraSwap.CodeRwaReceipt
open CodeRwaMachine (Result Cell Event interpret Path)
open CodeRwaSelect (Encoding select Accurate)
open CodeRwaBatch (preview proposed expected)
open CodeRwaDecode (Frame frame Proposal account asset quantity)
open CodePolicy (Loaded)
open Redemption (Config State Action)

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
  proposal : Option (List (Ledger.Op n) × Option Nat)

def effects (p : Option (Proposal n m)) := p.map fun u => (u.ops,u.result)

def resolve (f : Frame n) (v : Cell) : Option (Item n) :=
  match v with
  | .raw 0 => some (.scope 0)
  | .lit 4 => some (.table 4)
  | _ => (account f v).map Item.account <|> (asset f v).map Item.asset <|>
      (quantity f v).map Item.quantity

def values (r : Result) := r.log.filterMap fun e => match e with
  | .publish v => some v
  | _ => none

def report (f : CodeImage.File) (z : Encoding) (c : Config n) (s : State n m) (a : Fin n) (slot : Nat)
    (op : Action m) : Option (Receipt n) := do
  let r ← interpret f (select z c s a slot op)
  let items ← (values r).mapM (resolve (frame c s a op))
  return ⟨r,items,effects (preview f z c s a slot op)⟩

def observe (f : CodeImage.File) (z : Encoding) (c : Config n) (auth : Ledger.Admit n)
    (s : State n m) (a : Fin n) (slot : Nat) (op : Action m) :=
  (report f z c s a slot op,(CodeRwaCommit.execute f z c auth s a slot op).isSome)

variable {x : Loaded} {z : Encoding} {c : Config n} {s : State n m} {a : Fin n} {slot : Nat} {op : Action m}

theorem resolved {v : Cell}
    (pub : Event.publish v ∈ (CodeRwaSpec.spec (select z c s a slot op)).log) :
    ∃ item, resolve (frame c s a op) v = some item := by
  have bounded := Bool.and_eq_true_iff.mp (List.all_eq_true.mp CodeRwaFootprint.inspected
    _ (CodeRwaSpec.exhaustive (select z c s a slot op)))
  have mem := List.all_eq_true.mp bounded.1 _ pub
  simp only [CodeRwaFootprint.allowed,CodeRwaSelect.entrypoint,List.contains_iff_mem] at mem
  cases op with
  | report | window | request =>
    simp [CodeRwaSelect.method,CodeRwaFootprint.published] at mem
    repeat' first | (obtain rfl|mem := mem) | (subst v) | exact ⟨_,rfl⟩
  | settle id | cancel id =>
    cases found : s.ticket id with
    | none =>
      simp [select,CodeRwaSelect.cancel,CodeRwaSelect.settle,found,CodeRwaSpec.spec,
        CodeRwaSpec.abort,CodeRwaSpec.settle,CodeRwaSpec.cancel,CodeRwaSpec.locate] at pub
      subst v
      exact ⟨_,rfl⟩
    | some r =>
      simp [CodeRwaSelect.method,CodeRwaFootprint.published] at mem
      repeat' first | (obtain rfl|mem := mem) | (subst v) |
        (simp only [frame,found] <;> exact ⟨_,rfl⟩)

private theorem resolveAll {α β : Type} (xs : List α) (f : α → Option β)
    (each : ∀ x ∈ xs, ∃ y, f x = some y) : ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons h t ih =>
    obtain ⟨y,hy⟩ := each h (by simp)
    obtain ⟨ys,hys⟩ := ih fun x mem => each x (by simp [mem])
    exact ⟨y::ys,by simp [hy,hys]⟩

theorem captured (ok : CodeRwaImage.Checked x) (layout : Accurate z c s) :
    let r := CodeRwaSpec.spec (select z c s a slot op)
    ∃ items, (values r).mapM (resolve (frame c s a op)) = some items ∧
      report x.file z c s a slot op = some ⟨r,items,effects (expected c s a slot op)⟩ := by
  intro r
  have all : ∀ v ∈ values r, ∃ item, resolve (frame c s a op) v = some item := by
    intro v mem
    obtain ⟨e,hit,eq⟩ := List.mem_filterMap.mp mem
    cases e <;> simp at eq
    subst v
    exact resolved hit
  obtain ⟨items,read⟩ := resolveAll _ _ all
  refine ⟨items,read,?_⟩
  rw [report,CodeRwaTrace.image ok,proposed ok layout]
  simp [r] at read
  simp [read,r]

end SoraSwap.CodeRwaReceipt
