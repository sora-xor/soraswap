/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.GrantComparison

/-! Two accounts, one asset, and repeated payments of a single unit. -/
namespace SoraSwap.GrantExamples
open GrantComparison
open Ledger (Admit State Op allowed run commit)
open SignedHistory (Call log)

private def funded (q : Nat) : State 2 where
  policy a := if a = 0 then .unlimited else .absent
  supply a := if a = 0 then q else 0
  balance a i := if a = 0 ∧ i = 0 then q else 0

private def pay : Op 2 := ⟨0, .transfer 0 1 1⟩
private def permit : Admit 2 := fun _ _ => true
private def deny : Admit 2 := fun _ _ => false
private def keepOne : Admit 2 := fun s _ => decide (1 < s.balance 0 0)
private def entry : AssetAccess.Entry := ⟨"example.pay", true, .assetOps, .write .transfer⟩
private def batch (auth : Admit 2) (ops : List (Op 2)) : Call 2 :=
  ⟨⟨entry, auth, ops⟩, none⟩

/-- The grants agree everywhere on the opening state. After the common first
    payment the second is funded but would violate the one-unit reserve. -/
theorem later_denial :
    let s := funded 2
    let u := commit permit s [pay]
    let t := commit permit s [pay,pay]
    (∀ o, permit s o = keepOne s o) ∧
    run permit s [pay] = some u ∧ run keepOne s [pay] = some u ∧
    allowed u pay.asset pay.action = true ∧ permit u pay = true ∧ keepOne u pay = false ∧
    run permit s [pay,pay] = some t ∧ t.balance 0 1 = 2 ∧
    Stops permit keepOne s [pay,pay] t ∧
    commit keepOne s [pay,pay] = s ∧ log s [batch keepOne [pay,pay]] = [] := by
  refine ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  apply first_denial rfl
  intro h
  cases h

/-- With a third payment the unrestricted queue also fails, this time for
    lack of funds. The earlier grant difference leaves no committed evidence. -/
theorem both_reject :
    let s := funded 2
    let u := commit permit s [pay]
    let t := commit permit s [pay,pay]
    let xs := [batch permit [pay,pay,pay]]
    let ys := [batch keepOne [pay,pay,pay]]
    allowed u pay.asset pay.action = true ∧ permit u pay ≠ keepOne u pay ∧
    allowed t pay.asset pay.action = false ∧
    Aligned xs ys ∧ results s xs = [none] ∧ results s ys = [none] ∧
    finish s xs = s ∧ log s xs = [] ∧ Same s xs ys ∧
    ¬ Conflict [entry] [entry.name] s xs ys := by
  intro s u t xs ys
  have same : Same s xs ys := ⟨rfl,rfl,rfl⟩
  exact ⟨rfl, by change true ≠ false; decide, rfl, .next _ keepOne .empty,
    rfl, rfl, rfl, rfl, same, incompatible same⟩

/-- Flattening the queues loses the rollback boundary. With one unit to
    spend, the first payment survives only when submitted separately. -/
theorem atomic_boundaries :
    let s := funded 1
    let xs := [batch permit [pay,pay]]
    let ys := [batch permit [pay], batch permit [pay]]
    xs.flatMap (fun x => x.inv.ops) = ys.flatMap (fun x => x.inv.ops) ∧
    (finish s xs).balance 0 1 = 0 ∧ (finish s ys).balance 0 1 = 1 ∧
    log s xs = [] ∧ (log s ys).length = 1 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Two identical calls can produce the same committed payment on opposite
    attempts. The per-call outcomes still reveal a covered conflict. -/
theorem hidden_outcomes :
    let s := funded 2
    let xs := [batch permit [pay], batch deny [pay]]
    let ys := [batch deny [pay], batch permit [pay]]
    Aligned xs ys ∧ finish s xs = finish s ys ∧ log s xs = log s ys ∧
    (results s xs).map Option.isSome = [true,false] ∧
    (results s ys).map Option.isSome = [false,true] ∧
    Conflict [entry] [entry.name] s xs ys := by
  intro s xs ys
  have paired : Aligned xs ys := .next _ deny (.next _ permit .empty)
  refine ⟨paired, rfl, rfl, rfl, rfl, ?_⟩
  have mapped : AssetTrace.Mapped [entry] (xs.map Call.inv) := by
    simp [xs, batch, AssetTrace.Mapped]
    exact .here .transfer
  have compare := checked (bundle := [entry]) (compared := [entry.name])
    rfl rfl s xs ys paired mapped
  apply Classical.byContradiction
  intro absent
  have h := congrArg (List.map Option.isSome) (compare.mpr absent).1
  change [true,false] = [false,true] at h
  contradiction

end SoraSwap.GrantExamples
