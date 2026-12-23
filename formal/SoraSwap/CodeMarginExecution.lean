/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginDecode
import SoraSwap.CodeMarginSelect

/-! Resolve typed edits, transfer arguments and return cells separately.
Floor and ceil of the unshifted exposure product determine which
denominator the compiled recalc routine used. -/
namespace SoraSwap.CodeMarginExecution
open CodeMarginMachine (Cell Recalc)
open CodeMarginDecode (Edit Packet Raw expected)
open CodeMarginSelect (Frame select mode shifted charge)
open MarginExecution (Config Account)
open MarginExecution.Projection (empty recalc)
open Markets.Margin (S)

variable {n : Nat}

inductive Change (n : Nat) where
  | register (c : Config n)
  | configure (penalty : Nat)
  | account (x : Account n)

structure Proposal (n : Nat) where
  change : Change n
  ops : List (Ledger.Op n)
  returned : Option Nat

def rating (col exp w : Nat) : Recalc → Nat
  | .zero => 10000 * S
  | .normal => col * 100000000 * S / (exp * w / S)
  | .shifted => col * (100000000 * S) * S / (exp * w)

theorem calculated (col exp w : Nat) :
    rating col exp w (mode exp w) = recalc col exp w := by
  simp only [mode,recalc,shifted,decide_eq_true_eq]
  split
  · rfl
  · split <;> rfl

theorem health (col exp w : Nat) :
    rating col exp w (mode exp w) = Markets.Margin.health col exp w := by
  rw [calculated,MarginExecution.recalc_exact]

def actual (f : Frame n) (x : Account n) : Cell → Option Nat
  | .field (.key 3 _) => some x.collateral
  | .seize (.field (.key 5 _)) (.sum (.lit 13) _) (.lit 13) _ (.raw 2) =>
    some (charge x.exposure f.rate f.market.tick)
  | _ => none

def transfer (f : Frame n) : Option Packet → Option (List (Ledger.Op n))
  | none => some []
  | some (.authority,.field (.key 23 _),.field (.key 33 _),.qty) =>
    some [⟨f.market.asset,.transfer f.actor f.market.vault f.qty⟩]
  | some (.field (.key 23 _),.authority,.field (.key 33 _),.qty) =>
    some [⟨f.market.asset,.transfer f.market.vault f.actor f.qty⟩]
  | some (.field (.key 23 _),.field (.key 20 _),.field (.key 33 _),v) => do
    let amount ← actual f (← f.row) v
    return [⟨f.market.asset,.transfer f.market.vault f.market.controller amount⟩]
  | _ => none

def read (f : Frame n) : Cell → Option (Option Nat)
  | .raw 0 => some none
  | v => do return some (← actual f (← f.row) v)

def rated (c : Config n) (x : Account n) (r : Recalc) :=
  {x with healthBps := rating x.collateral x.exposure c.weight r}

def write (f : Frame n) : Edit → Option (Change n)
  | .register =>
    some (.register ⟨f.actor,f.market.vault,f.market.asset,f.risk.toNat,
      f.threshold.toNat,f.market.tick⟩)
  | .configure => some (.configure f.penalty.toNat)
  | .approve => do
    let x ← f.row
    return .account {x with approval := f.qty}
  | .deposit fresh r => do
    let x ← if fresh then some (empty f.actor) else f.row
    return .account (rated f.market {x with collateral := x.collateral + f.qty} r)
  | .withdraw r => do
    let x ← f.row
    return .account (rated f.market {x with collateral := x.collateral - f.qty} r)
  | .lock r => do
    let x ← f.row
    return .account (rated f.market {x with exposure := x.exposure + f.qty} r)
  | .release r => do
    let x ← f.row
    return .account (rated f.market {x with exposure := x.exposure - f.qty} r)
  | .liquidate v => do
    let x ← f.row
    let amount ← actual f x v
    return .account {x with
      collateral := x.collateral - amount,exposure := 0,healthBps := 10000*S,liquidations := x.liquidations + 1}

def resolve (f : Frame n) (raw : Raw) : Option (Proposal n) := do
  return ⟨← write f raw.edit,← transfer f raw.transfer,← read f raw.returned⟩

def dry (f : Frame n) := (expected (select f)).bind (resolve f)

end SoraSwap.CodeMarginExecution
