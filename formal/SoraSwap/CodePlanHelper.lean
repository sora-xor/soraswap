/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePlanHelperPaths
import SoraSwap.CodePoolBundle
import SoraSwap.CodePoolInverseEval
import SoraSwap.BinCache

/-!
Instantiate the executed helper paths with signed links, optional
reserves and ledger definitions. Numeric operations use the same
successful, representable arithmetic boundary as the pool inverse.
The maps return decoded values of the types certified by CodePlanImage.
-/
namespace SoraSwap.CodePlanHelper
open CodeImage (File)
open CodePlanImage (Verified)
open SwapArithmetic (Config)
open SwapArithmetic.Projection (tick)
open BinIndex (first last)

abbrev Links := Nat → Int → Option Int
abbrev Reserves := Nat → Int → Option Nat
abbrev Scale := Option (Fin 29)

def distance (f : File) (id : Int) : Option Nat := do
  match ← inspect f (.absolute (decide (id < 0))) with
  | (.success .negated,[]) => some (-id).toNat
  | (.success (.arg 0),[]) => some id.toNat
  | _ => none

def neighbor (read : Links) (descending : Bool) (id : Int) :=
  if descending then (read 25 id).getD first else (read 26 id).getD last

def adjacent (f : File) (read : Links) (descending : Bool) (id : Int) : Option Int := do
  let present := (read (if descending then 25 else 26) id).isSome
  let k := neighbor read descending id
  let valid := if descending then decide (k < id) else decide (id < k)
  match ← inspect f (.adjacent descending present valid) with
  | (.success (.field i),_) => read i id
  | (.success (.lit 30),_) => some (-200001)
  | (.success (.lit 29),_) => some 200001
  | _ => none

def reserve (f : File) (read : Reserves) (base : Bool) (id : Int) : Option Nat := do
  let present := (read (if base then 18 else 20) id).isSome
  match ← inspect f (.reserve base present) with
  | (.success (.field i),_) => read i id
  | (.success (.lit 37),_) => some 0
  | _ => none

def precision (f : File) (definition : Option Scale) : Option Nat := do
  match ← inspect f (.definition definition.isSome definition.join.isSome) with
  | (.success .scale,[3]) => definition.join.map Fin.val
  | (.success (.lit 41),[3]) => some 28
  | _ => none

def rounded (f : File) (amount : Nat) (digits : Scale) : Option Nat := do
  let (.success .rounded,[]) ← inspect f .floor | none
  CodePoolInverse.round false amount 1 1 (tick digits)

def available (f : File) (balance minimum : Nat) (digits : Scale) : Option Nat := do
  match ← inspect f (.available (decide (balance ≤ minimum))) with
  | (.success (.lit 37),[]) => some 0
  | (.success .payable,[]) => CodePoolInverse.round false (balance-minimum) 1 1 (tick digits)
  | _ => none

variable {f : File}

theorem magnitude (image : Verified f) (id : Int) : distance f id = some id.natAbs := by
  rw [distance,inspected image]
  by_cases negative : id < 0 <;> simp [expected,negative] <;> omega

theorem next (image : Verified f) (read : Links) (descending : Bool) (id : Int) :
    let k := neighbor read descending id
    adjacent f read descending id =
      if (if descending then k < id else id < k) then some k else none := by
  rw [adjacent,inspected image]
  cases descending with
  | false =>
    cases h : read 26 id with
    | none => by_cases lt : id < last <;> simp [neighbor,expected,h,lt] <;> rfl
    | some k => by_cases lt : id < k <;> simp [neighbor,expected,h,lt]
  | true =>
    cases h : read 25 id with
    | none => by_cases lt : first < id <;> simp [neighbor,expected,h,lt] <;> rfl
    | some k => by_cases lt : k < id <;> simp [neighbor,expected,h,lt]

theorem missing (image : Verified f) (read : Links) (descending : Bool) (id : Int)
    (inside : BinIndex.InRange id) (absent : read (if descending then 25 else 26) id = none) :
    adjacent f read descending id = some (if descending then first else last) := by
  rw [next image]
  cases descending <;> simp [neighbor] at absent ⊢ <;> simp [absent,inside.1,inside.2]

/-- In the swap model, direction is already reflected. The one storage
    assumption identifies the oriented link at this key, including the
    missing-neighbor case. Strict order follows from the index invariant. -/
theorem directed (image : Verified f) (read : Links) (p : SwapExecution.Pool)
    (links : BinIndex.Valid p.ids p.active p.step) (k : Int)
    (live : k ∈ p.ids ∨ k = p.active)
    (same : neighbor read p.cfg.baseInput (BinCache.orient p.cfg.baseInput k) =
      BinCache.orient p.cfg.baseInput (p.step k)) :
    adjacent f read p.cfg.baseInput (BinCache.orient p.cfg.baseInput k) =
      some (BinCache.orient p.cfg.baseInput (p.step k)) := by
  have order := (links.links k (.inr live)).1
  rw [next image,same]
  cases h : p.cfg.baseInput <;> simp [BinCache.orient,order]

theorem reserves (image : Verified f) (read : Reserves) (base : Bool) (id : Int) :
    reserve f read base id = some ((read (if base then 18 else 20) id).getD 0) := by
  rw [reserve,inspected image]
  cases base with
  | false => cases h : read 20 id <;> simp [expected,h]
  | true => cases h : read 18 id <;> simp [expected,h]

theorem digits (image : Verified f) (definition : Option Scale) :
    precision f definition = definition.map (fun d => (d.getD 28).val) := by
  rw [precision,inspected image]
  obtain _ | _ | d := definition <;> rfl

theorem floor (image : Verified f) (amount : Nat) (digits : Scale) :
    rounded f amount digits = some (Pricing.down amount 1 (tick digits)) := by
  rw [rounded,inspected image]
  simp [expected,CodePoolInverse.round]

theorem payable (image : Verified f) (balance minimum : Nat) (digits : Scale) :
    available f balance minimum digits =
      some (SwapArithmetic.Projection.available balance minimum (tick digits)) := by
  rw [available,inspected image]
  by_cases small : balance ≤ minimum <;>
    simp [expected,small,CodePoolInverse.round,SwapArithmetic.Projection.available]

structure Semantics (f : File) : Prop where
  paths : ∀ q, inspect f q = some (expected q)
  absolute : ∀ id, distance f id = some id.natAbs
  adjacent : ∀ read descending id,
    let k := neighbor read descending id
    CodePlanHelper.adjacent f read descending id =
      if (if descending then k < id else id < k) then some k else none
  reserve : ∀ read base id, CodePlanHelper.reserve f read base id =
    some ((read (if base then 18 else 20) id).getD 0)
  precision : ∀ definition, CodePlanHelper.precision f definition =
    definition.map (fun d => (d.getD 28).val)
  floor : ∀ amount digits, rounded f amount digits = some (Pricing.down amount 1 (tick digits))
  available : ∀ balance minimum digits, CodePlanHelper.available f balance minimum digits =
    some (SwapArithmetic.Projection.available balance minimum (tick digits))
  adjusted : ∀ (c : Config) gross, CodePoolInverse.dispatch f 2991 [gross,c.fee] =
    some (SwapArithmetic.Projection.adjusted c gross)
  multiplier : ∀ c : Config, CodePoolInverse.feeCall f 3025 [c.fee] =
    some (SwapArithmetic.Projection.multiplier c)
  least : ∀ a b, CodePoolInverse.dispatch f 3731 [a,b] = some (min a b)

theorem verifiedFile (planner : Verified f) (arithmetic : CodePoolInverse.check f = true) :
    Semantics f := by
  have table := CodePoolInverse.checked arithmetic
  exact ⟨inspected planner,magnitude planner,next planner,reserves planner,digits planner,
    floor planner,payable planner,CodePoolInverse.net table,CodePoolInverse.fee table,
    CodePoolInverse.least table⟩

theorem verified {x : CodePolicy.Loaded} (image : CodePoolBundle.Checked x) :
    Semantics x.file := by
  exact verifiedFile image.planner image.arithmetic

end SoraSwap.CodePlanHelper
