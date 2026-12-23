/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginFootprint

/-! Interpret publish events in order. Market names are symbolic input
and stored slots, just like the account key in the storage trace. The
caller supplies the names when rendering the observation. Recalculation
reads the adjusted quantities, while seizure uses the original collateral. -/
namespace SoraSwap.CodeMarginPublic
open CodeMarginMachine (Cell Result Event)
open CodeMarginSpec (spec)
open CodeMarginSelect (Frame select charge)
open CodeMarginExecution (Proposal dry)
open MarginExecution (Account)

variable {n : Nat}

inductive Item (n : Nat) where
  | account (id : Fin n)
  | asset (id : Ledger.Asset)
  | market (stored : Bool)
  | quantity (amount : Nat)
  | scope (value : Nat)
  | table (index : Nat)
  deriving DecidableEq

structure Receipt (n : Nat) where
  trace : Result
  publications : List (Item n)
  proposal : Option (List (Ledger.Op n) × Option Nat)

def effects (p : Option (Proposal n)) := p.map fun q => (q.ops,q.returned)

def collateral (f : Frame n) (x : Account n) :=
  match f.method with
  | .deposit => x.collateral + f.qty
  | .withdraw => x.collateral - f.qty
  | _ => x.collateral

def exposure (f : Frame n) (x : Account n) :=
  match f.method with
  | .lock => x.exposure + f.qty
  | .release => x.exposure - f.qty
  | _ => x.exposure

def resolve (f : Frame n) : Cell → Option (Item n)
  | .raw 0 => some (.scope 0)
  | .lit 17 => some (.table 17)
  | .field (.key 1 _) => f.row.map fun x => .account x.owner
  | .field (.key 20 _) => some (.account f.market.controller)
  | .field (.key 23 _) => some (.account f.market.vault)
  | .field (.key 33 _) => some (.asset f.market.asset)
  | .field (.key 15 _) => some (.market true)
  | .field (.key 3 _) => f.row.map fun x => .quantity (collateral f x)
  | .field (.key 5 _) => f.row.map fun x => .quantity (exposure f x)
  | .seize .. => f.row.map fun x => .quantity (charge x.exposure f.rate f.market.tick)
  | .qty => some (.quantity f.qty)
  | .market => some (.market false)
  | .authority => some (.account f.actor)
  | _ => none

def values (r : Result) := r.log.filterMap fun e => match e with
  | .publish v => some v
  | _ => none

variable {f : Frame n} {v : Cell}

theorem listed (pub : Event.publish v ∈ (spec (select f)).log) :
    v ∈ CodeMarginFootprint.published f.method := by
  have mem := (CodeMarginFootprint.bounded (p := select f) rfl).1 _ pub
  simpa only [CodeMarginFootprint.allowed,CodeMarginSelect.entry,List.contains_iff_mem] using mem

theorem present (pub : Event.publish v ∈ (spec (select f)).log) (empty : f.row = none) :
    ∃ item, resolve f v = some item := by
  have mem := listed pub
  cases h : f.method <;> simp [h,CodeMarginFootprint.published] at mem
  case configure => rcases mem with rfl|rfl|rfl <;> exact ⟨_,rfl⟩
  all_goals first | (subst v; exact ⟨_,rfl⟩) | skip
  all_goals
    simp only [select,h,empty,CodeMarginSelect.deposit,CodeMarginSelect.withdraw,
      CodeMarginSelect.approve,CodeMarginSelect.lock,CodeMarginSelect.release,
      CodeMarginSelect.liquidate] at pub
    repeat' split at pub
    all_goals
      simp [spec,CodeMarginSpec.deposit,CodeMarginSpec.withdraw,
        CodeMarginSpec.approve,CodeMarginSpec.lock,CodeMarginSpec.release,CodeMarginSpec.liquidate,
        CodeMarginSpec.abort,CodeMarginSpec.success,CodeMarginSpec.get,CodeMarginSpec.set,
        CodeMarginSpec.listed,CodeMarginSpec.control,CodeMarginSpec.equal,CodeMarginSpec.funding,
        CodeMarginSpec.prepared,CodeMarginSpec.status,CodeMarginSpec.positive,CodeMarginSpec.fresh,
        CodeMarginSpec.added,CodeMarginSpec.pay,CodeMarginSpec.recalc,CodeMarginSpec.marketOf,
        CodeMarginSpec.existsRow,CodeMarginSpec.rating] at pub
      repeat' first | (obtain rfl|pub := pub) | (subst v) | exact ⟨_,rfl⟩

theorem resolved (pub : Event.publish v ∈ (spec (select f)).log) :
    ∃ item, resolve f v = some item := by
  cases row : f.row with
  | none => exact present pub row
  | some x =>
    have mem := listed pub
    cases h : f.method <;> simp [h,CodeMarginFootprint.published] at mem <;>
      repeat' first | (obtain rfl|mem := mem) | (subst v) | exact ⟨_,rfl⟩ |
        (solve | simp [resolve,CodeMarginSpec.value,CodeMarginSpec.key,CodeMarginSpec.owed,row])

end SoraSwap.CodeMarginPublic
