/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSeedDecode
import SoraSwap.SeedPosted

/-! Interpret executor comparisons on representable quantities. Neither zero
amounts nor equal endpoints emit transfers in the move_seed helper. -/
namespace SoraSwap.CodeSeedRules
open CodeSeedGuards (Input select inspect)
open CodeSeedDecode (decode decoded expected)
open CodePolicy (Loaded)
open CodeSeedSpec (spec)

variable {n : Nat} {x : Loaded}

def payment (src dst : Fin n) (q : Nat) : Input :=
  {method := .move, test := fun
    | 480 => decide (0 < q)
    | 526 => decide (dst = src)
    | _ => false}

def move (file : CodeImage.File) (src dst : Fin n) (asset : Ledger.Asset) (q : Nat) :
    Option (List (Ledger.Op n)) := do
  match ← decode file (payment src dst q) with
  | .transfer => return [⟨asset,.transfer src dst q⟩]
  | .skip => return []
  | _ => none

theorem moved (h : CodeSeedImage.Checked x) (src dst : Fin n) (asset : Ledger.Asset) (q : Nat) :
    move x.file src dst asset q =
      some (if dst = src then [] else AuctionSettlement.Projection.leg src dst asset q) := by
  by_cases positive : 0 < q <;> by_cases same : dst = src <;>
    simp [move,decoded h,payment,select,positive,same,expected,AuctionSettlement.Projection.leg]

def seedInput (paused : Bool) (factory actor : Fin n) (u w minted : Nat) : Input :=
  {method := .root .seed, test := fun
    | 569 => !paused
    | 591 => decide (actor = factory)
    | 602 => decide (0 < u)
    | 806 => decide (0 < w)
    | 689 => decide (0 < minted)
    | _ => false}

def check (paused : Bool) (factory actor : Fin n) (u w minted : Nat) : CodeSeedMachine.Seed :=
  if paused then .paused else if actor ≠ factory then .authority else if u = 0 then .base
  else if w = 0 then .quote else if minted = 0 then .shares else .valid

theorem selected (paused : Bool) (factory actor : Fin n) (u w minted : Nat) :
    select (seedInput paused factory actor u w minted) = .seed (check paused factory actor u w minted) := by
  simp [select,seedInput,CodeSeedGuards.seed,check,Nat.not_lt]

theorem reply (h : CodeSeedImage.Checked x) (paused : Bool) (factory actor : Fin n) (u w minted : Nat) :
    inspect x.file (seedInput paused factory actor u w minted) =
      some (spec (.seed (check paused factory actor u w minted))) := by
  rw [CodeSeedGuards.actual h,selected]

theorem recognized (h : CodeSeedImage.Checked x) (paused : Bool) (factory actor : Fin n)
    (u w minted : Nat) :
    decode x.file (seedInput paused factory actor u w minted) =
      if paused = false ∧ actor = factory ∧ 0 < u ∧ 0 < w ∧ 0 < minted then some .seed else none := by
  rw [decoded h,selected]
  cases paused <;> by_cases eq : actor = factory <;>
    simp [check,expected,eq,Nat.pos_iff_ne_zero]
  by_cases a : u = 0 <;> by_cases b : w = 0 <;> by_cases d : minted = 0 <;>
    simp [a,b,d]

end SoraSwap.CodeSeedRules
