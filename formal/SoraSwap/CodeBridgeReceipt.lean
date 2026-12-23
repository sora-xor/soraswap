/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBridgeFootprint
import SoraSwap.CodeBridgeDeterminism

/-!
Observe the symbolic trace and concrete host publications even on
failed guards. Expose the proposed ledger packet list separately from
the admission bit. No claim of confidentiality for on-chain records.
-/
namespace SoraSwap.CodeBridgeReceipt
open CodeBridgeMachine (Result Cell Event interpret Path)
open CodeBridgeSelect (Encoding)
open CodeBridgeDeterminism (path frame)
open CodeBridgeApproval (registration method)
open CodeBridgeDecode (Frame Proposal account asset quantity)
open CodePolicy (Loaded)
open BridgePosted (Manager State Action)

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
  proposal : Option (List (Ledger.Op n) × Option Nat)

def effects {α : Type} (p : Option (Proposal n α)) := p.map fun u => (u.op.toList,u.result)

def proposed (f : CodeImage.File) (z : Encoding) (c : Manager n) (s : State n) (a : Fin n) :
    Action n → Option (List (Ledger.Op n) × Option Nat)
  | .register k coin h d =>
    effects (CodeBridgeListing.preview f s.book (registration c a k coin h d))
  | .relay e => effects (CodeBridgeCommit.preview f z c.registry c.controls s.cash e)

def expected (c : Manager n) (s : State n) (a : Fin n) :
    Action n → Option (List (Ledger.Op n) × Option Nat)
  | .register k coin h d =>
    let r := registration c a k coin h d
    if CodeBridgeListing.allowed s.book r then some ((CodeBridgeListing.fee r).toList,none) else none
  | .relay e =>
    if Settlement.permitted c.registry c.controls s.cash e then
      some ((Settlement.operation c.registry e).toList,CodeBridgePlan.result s.cash e) else none

def success (f : CodeImage.File) (z : Encoding) (c : Manager n) (auth : Ledger.Admit n)
    (s : State n) (a : Fin n) : Action n → Bool
  | .register k coin h d =>
    (CodeBridgeListing.execute f auth s.book (registration c a k coin h d)).isSome
  | .relay e => (CodeBridgeCommit.execute f z c.registry c.controls auth s.cash e).isSome

def resolve (c : Manager n) (f : Frame n) (v : Cell) : Option (Item n) :=
  match v with
  | .raw 0 => some (.scope 0)
  | .lit 5 => some (.table 5)
  | .field 18 => some (.account c.controls.proofAuthority)
  | _ => (account f v).map Item.account <|> (asset f v).map Item.asset <|>
      (quantity f v).map Item.quantity

def values (r : Result) := r.log.filterMap fun e => match e with
  | .publish v => some v
  | _ => none

def report (f : CodeImage.File) (z : Encoding) (c : Manager n) (s : State n) (a : Fin n)
    (op : Action n) : Option (Receipt n) := do
  let r ← interpret f (path z c s a op)
  let items ← (values r).mapM (resolve c (frame c a op))
  return ⟨r,items,proposed f z c s a op⟩

def observe (f : CodeImage.File) (z : Encoding) (c : Manager n) (auth : Ledger.Admit n)
    (s : State n) (a : Fin n) (op : Action n) :=
  (report f z c s a op,success f z c auth s a op)

variable {x : Loaded} {z : Encoding} {c : Manager n} {s : State n} {a : Fin n} {op : Action n}

theorem resolved {v : Cell}
    (pub : Event.publish v ∈ (CodeBridgeSpec.spec (path z c s a op)).log) :
    ∃ item, resolve c (frame c a op) v = some item := by
  have bounded := Bool.and_eq_true_iff.mp (List.all_eq_true.mp CodeBridgeFootprint.inspected
    _ (CodeBridgeSpec.exhaustive (path z c s a op)))
  have mem := List.all_eq_true.mp bounded.1 _ pub
  simp only [CodeBridgeFootprint.allowed,CodeBridgeDeterminism.entrypoint,List.contains_iff_mem] at mem
  cases op
  case relay e =>
    obtain ⟨i,j,q,dir⟩ := e
    cases dir <;> simp [method,Settlement.Call.outgoing,CodeBridgeFootprint.published] at mem <;>
      repeat' first | (obtain rfl|mem := mem) | (subst v) | exact ⟨_,rfl⟩
  simp [method,CodeBridgeFootprint.published] at mem
  repeat' first | (obtain rfl|mem := mem) | (subst v) | exact ⟨_,rfl⟩

private theorem resolveAll {α β : Type} (xs : List α) (f : α → Option β)
    (each : ∀ x ∈ xs, ∃ y, f x = some y) : ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons h t ih =>
    obtain ⟨y,hy⟩ := each h (by simp)
    obtain ⟨ys,hys⟩ := ih fun x mem => each x (by simp [mem])
    exact ⟨y::ys,by simp [hy,hys]⟩

theorem planned (ok : CodeBridgeImage.Checked x) :
    proposed x.file z c s a op = expected c s a op := by
  cases op with
  | register =>
    rw [proposed,CodeBridgeListing.proposed ok,expected]
    split <;> rfl
  | relay =>
    rw [proposed,CodeBridgeCommit.proposed ok,expected,CodeBridgePlan.expected]
    split <;> rfl

theorem captured (ok : CodeBridgeImage.Checked x) :
    let r := CodeBridgeSpec.spec (path z c s a op)
    ∃ items, (values r).mapM (resolve c (frame c a op)) = some items ∧
      report x.file z c s a op = some ⟨r,items,expected c s a op⟩ := by
  intro r
  have all : ∀ v ∈ values r, ∃ item, resolve c (frame c a op) v = some item := by
    intro v mem
    obtain ⟨e,hit,eq⟩ := List.mem_filterMap.mp mem
    cases e <;> simp at eq
    subst v
    exact resolved hit
  obtain ⟨items,read⟩ := resolveAll _ _ all
  refine ⟨items,read,?_⟩
  rw [report,CodeBridgeTrace.image ok,planned ok]
  simp [r] at read
  simp [read,r]

end SoraSwap.CodeBridgeReceipt
