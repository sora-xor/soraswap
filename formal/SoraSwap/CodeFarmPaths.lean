/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmGuards

/-! Classify the symbolic paths by inputs to one frame. Witnesses need no
oracle for the individual tests. They make no reachability claim about
a surrounding call, a sequence of transactions or a deployed farm. -/
namespace SoraSwap.CodeFarmPaths
open CodeFarmMachine (Path)
open CodeFarmQuestions (paths exhaustive)
open CodeFarmSelect (Input select evaluate)
open CodeFarmGuards (inspect satisfies)
open CodeFarmSpec (spec)

def feasible : Path → Bool
  | .advance (.emit _ false) | .accrue false (.fractional false _ _) => false
  | _ => true

/-- A later slot, positive rate and available budget force positive emission
even when capped. Without a remainder, fractional credit needs a nonzero
carry debt, which always causes a present carry read. -/
theorem necessary {f : Input} {p : Path} (h : satisfies f p = true) : feasible p = true := by
  unfold feasible
  split
  · simp [satisfies,CodeFarmQuestions.required,CodeFarmQuestions.advance,evaluate] at h
    have raw : 0 < f.raw := Nat.mul_pos (by omega) (by unfold FarmLedger.Updates.period; omega)
    have amount : 0 < f.amount := by unfold Input.amount; split <;> omega
    omega
  · simp [satisfies,CodeFarmQuestions.required,CodeFarmQuestions.accrue,
      evaluate,Input.carry] at h
    omega
  · rfl

/-- The inputs also have enough aggregate stake, bounded carry shares
and a current position in the sense of the arithmetic proofs. -/
def Valid (f : Input) : Prop :=
  f.position.stake ≤ f.total ∧
  (f.farm.index.remainder = 0 ∨ f.farm.index.remainder < f.farm.index.basis) ∧
  (f.stored = false → f.position.carryDebt = 0) ∧
  FarmAccrual.Current f.farm.index f.position

instance (f : Input) : Decidable (Valid f) := by
  unfold Valid FarmAccrual.Current
  infer_instance

def witness : Path → Option Input
  | .advance (.emit _ false) | .accrue false (.fractional false _ _) => none
  | .advance .rewind => some {method := .advance, farm := ⟨1,0,⟨0,0,0⟩⟩}
  | .advance .empty => some {method := .advance, height := 1}
  | .advance .idle => some {method := .advance, height := 1, total := 1}
  | .advance .unfunded => some {method := .advance, height := 1, total := 1, rate := 1}
  | .advance (.emit cap true) =>
    some {method := .advance, height := 1, total := 1, rate := if cap then 2 else 1,
          farm := ⟨0,1,⟨0,0,0⟩⟩}
  | .accrue stored .empty => some {method := .accrue, stored}
  | .accrue stored (.simple changed) =>
    some {method := .accrue, stored, total := 1, position := ⟨1,0,0,0,0⟩,
          farm := ⟨0,0,⟨changed.toNat,0,0⟩⟩}
  | .accrue stored (.fractional rem earned sole) =>
    -- A stake of one with remainder one and basis two has zero carry share.
    -- With no remainder use one unit of carry debt and offset it in the index.
    let debt := (!rem).toNat
    some {method := .accrue, stored, total := if sole then 1 else 2,
          position := ⟨1,0,debt,0,0⟩, farm := ⟨0,0,⟨debt + earned.toNat,rem.toNat,2⟩⟩}
  | .owner owner => some {method := .owner, owner}
  | .move (some self) => some {method := .move, qty := 1, self}
  | .checked conversion => some {method := .checked, conversion}
  | .carry (some rem) => some {method := .carry, qty := 1, farm := ⟨0,0,⟨0,rem.toNat,2⟩⟩}
  | .claim (some (custom,paid)) =>
    some {method := .root .claim, definition := some custom, qty := paid.toNat}
  | .fund b => some {method := .root .fund, qty := b.toNat}
  | .stake (some fresh) =>
    some {method := .root .stake, qty := 1, owner := if fresh then none else some true}
  | .unstake (some enough) =>
    some {method := .root .unstake, qty := 1, total := 1, position := ⟨enough.toNat,0,0,0,0⟩}
  | .mirror true => some {method := .root .mirror, owner := some true}
  | .debt (some stored) => some {method := .root .debt, owner := some true, stored}
  | p => some {method := p.frame}

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem count : paths.Nodup ∧ paths.length = 65 ∧
    (paths.filter feasible).length = 59 ∧ (paths.filter fun p => !feasible p).length = 6 := by
  decide +kernel

theorem certified (p : Path) :
    match witness p with
    | none => feasible p = false
    | some f => select f = p ∧ Valid f := by
  have all : paths.all (fun q => match witness q with
      | none => !feasible q
      | some f => decide (select f = q ∧ Valid f)) = true := by decide +kernel
  have h := List.all_eq_true.mp all p (exhaustive p)
  cases h' : witness p <;> simpa [h'] using h

theorem classification (p : Path) : (∃ f, select f = p) ↔ feasible p = true := by
  constructor
  · rintro ⟨f,rfl⟩
    exact necessary (CodeFarmGuards.ready f)
  intro hp
  have cert := certified p
  cases eq : witness p with
  | none => simp [eq,hp] at cert
  | some f =>
    rw [eq] at cert
    exact ⟨f,cert.1⟩

theorem noWitness (p : Path) : witness p = none ↔ ¬ ∃ f, select f = p := by
  have cert := certified p
  constructor
  · intro missing
    rw [missing] at cert
    change feasible p = false at cert
    simp [classification,cert]
  intro impossible
  cases eq : witness p with
  | none => rfl
  | some f =>
    rw [eq] at cert
    exact False.elim (impossible ⟨f,cert.1⟩)

theorem replay {x : CodePolicy.Loaded} (ok : CodeFarmImage.Checked x)
    {p : Path} {f : Input} (given : witness p = some f) :
    f.method = p.frame ∧ select f = p ∧ Valid f ∧ inspect x.file f = some (spec p) := by
  have cert := certified p
  rw [given] at cert
  obtain ⟨selected,valid⟩ := cert
  exact ⟨by rw [← selected,CodeFarmSelect.frame],selected,valid,
    by rw [CodeFarmGuards.actual ok,selected]⟩

/-- Different paths may have identical logs and results. None of the six
excluded paths has the same full transcript as a feasible one. -/
theorem separated {p q : Path} (hp : feasible p = true) (eq : spec p = spec q) :
    feasible q = true := by
  have all : paths.all (fun a => feasible a || paths.all (fun b =>
      !feasible b || decide (spec b ≠ spec a))) = true := by decide +kernel
  have h := List.all_eq_true.mp all q (exhaustive q)
  by_cases hq : feasible q = true
  · exact hq
  simp [hq] at h
  have impossible := h p (exhaustive p)
  simp [hp,eq] at impossible

theorem transcripts {x : CodePolicy.Loaded} (ok : CodeFarmImage.Checked x) (p : Path) :
    (∃ f, inspect x.file f = some (spec p)) ↔ feasible p = true := by
  constructor
  · rintro ⟨f,seen⟩
    rw [CodeFarmGuards.actual ok] at seen
    exact separated (necessary (CodeFarmGuards.ready f)) (Option.some.inj seen)
  intro hp
  obtain ⟨f,eq⟩ := (classification p).mpr hp
  exact ⟨f,by rw [CodeFarmGuards.actual ok,eq]⟩

end SoraSwap.CodeFarmPaths
