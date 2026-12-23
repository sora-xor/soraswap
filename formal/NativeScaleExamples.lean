/- SPDX-License-Identifier: Apache-2.0 -/
import NativeScale

/-!
Synthetic two-account ledger with whole-unit assets. Check the projected
operations and the actual Iroha ledger replay by kernel reduction, and use
the batch theorem to compare all balances and supplies across both models.
-/
namespace SoraSwap.NativeScaleExamples

open Ledger LedgerScale NativeScale

def m : Layout 2 where
  id a := ⟨a⟩
  key a i := ⟨⟨i.val⟩, ⟨a⟩, .global⟩
  spec _ := ⟨some 0⟩
  definition _ _ := rfl
  distinct eq := congrArg Iroha.AssetDefId.id eq
  separated eq := Fin.ext (congrArg (fun k : Iroha.AssetKey => k.account.id) eq)

def initial : State 2 := ⟨fun _ => .absent, fun _ => 0, fun _ _ => 0⟩

def native : Iroha.Ledger :=
  ⟨fun _ => none, fun _ => none, fun _ => 0, fun a => decide (a.id < 2)⟩

def allow : Admit 2 := fun _ _ => true
def unit := 10 ^ 28

def routed : List (Op 2) :=
  [⟨7, .registerOnce⟩, ⟨7, .mint 0 (3 * unit)⟩,
   ⟨7, .transfer 0 1 (2 * unit)⟩, ⟨7, .transfer 1 1 (2 * unit)⟩]

def burned := routed ++ [⟨7, .burn 0 unit⟩, ⟨7, .burn 1 (2 * unit)⟩]
def fractional := routed ++ [⟨7, .transfer 0 1 1⟩]

set_option exponentiation.threshold 512 in
private theorem start : Safe m.scale initial := by
  refine ⟨fun _ => rfl, fun _ => Nat.zero_le _, fun _ => Nat.dvd_zero _,
    fun _ _ => Nat.dvd_zero _, fun _ => Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))⟩

private theorem related : Matches m initial native := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

private theorem ready (o : Op 2) : Ready m native o := by
  unfold Ready
  cases o.action <;> simp [native, m]

private def rows (v : Iroha.Ledger) :=
  (v.spec (m.id 7), v.supply (m.id 7), v.bal (m.key 7 0), v.bal (m.key 7 1))

def Realized (ops : List (Op 2)) (supply : Nat) (first second : Option Nat) : Prop :=
  ∃ t v, run allow initial ops = some t ∧ run (checked m.scale allow) initial ops = some t ∧
    Iroha.replay (ops.map m.event) native = .ok v ∧ Matches m t v ∧
    t.policy 7 = .closed ∧ t.supply 7 = supply ∧
    t.balance 7 0 = first.getD 0 ∧ t.balance 7 1 = second.getD 0 ∧
    v.spec (m.id 7) = some (m.spec 7) ∧ v.supply (m.id 7) = supply ∧
    v.bal (m.key 7 0) = first ∧ v.bal (m.key 7 1) = second

private theorem realize {ops : List (Op 2)} {supply : Nat} {first second : Option Nat}
    (app : (run (checked m.scale allow) initial ops).map (fun t => t.policy 7) = some .closed)
    (host : (Iroha.replay (ops.map m.event) native).toOption.map rows =
      some (some (m.spec 7), supply, first, second)) :
    Realized ops supply first second := by
  obtain ⟨t, ok, closed⟩ := Option.map_eq_some_iff.mp app
  obtain ⟨v, replay, matchesAll, _⟩ := NativeScale.batch related start (fun o _ => ready o) ok
  rw [replay] at host
  simp only [Except.toOption, Option.map_some, Option.some.injEq, rows, Prod.mk.injEq] at host
  obtain ⟨registered, total, src, dst⟩ := host
  refine ⟨t, v, ((checked_run start).mp ok).1, ok, replay, matchesAll, closed,
    (matchesAll.supply 7).symm.trans total, ?_, ?_, registered, total, src, dst⟩
  · rw [← matchesAll.balances, Iroha.Ledger.amount, src]
  · rw [← matchesAll.balances, Iroha.Ledger.amount, dst]

set_option maxRecDepth 4096 in
/-- The self-transfer leaves the two credited units unchanged. Burning
    both balances removes the rows but keeps the registered definition. -/
theorem accepted :
    Realized routed (3 * unit) (some unit) (some (2 * unit)) ∧ Realized burned 0 none none := by
  exact ⟨realize (by decide +kernel) (by decide +kernel),
    realize (by decide +kernel) (by decide +kernel)⟩

private def refusal (result : Except Iroha.Err Iroha.Ledger) :=
  match result with
  | .error reason => some reason
  | .ok _ => none

set_option maxRecDepth 4096 in
/-- One 10⁻²⁸ subunit is funded but misaligned. Both the scale guard and
    the native replay refuse the batch after the same successful prefix. -/
theorem unaligned :
    (run allow initial fractional).isSome = true ∧
    run (checked m.scale allow) initial fractional = none ∧
    commit (checked m.scale allow) initial fractional = initial ∧
    Iroha.replay (fractional.map m.event) native = .error .spec := by
  have failed : run (checked m.scale allow) initial fractional = none := by
    apply Option.isNone_iff_eq_none.mp
    decide +kernel
  have reason : refusal (Iroha.replay (fractional.map m.event) native) = some .spec := by
    decide +kernel
  refine ⟨by decide +kernel, failed, by rw [commit, failed]; rfl, ?_⟩
  cases outcome : Iroha.replay (fractional.map m.event) native <;>
    simp [outcome, refusal] at reason ⊢
  exact reason

end SoraSwap.NativeScaleExamples

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeScaleExamples.accepted, `SoraSwap.NativeScaleExamples.unaligned] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked registration, mint, transfer, self-transfer, burn and scale refusal"
