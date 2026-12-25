/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBridgeReserve

/-!
Refresh an application's finite ledger view after a native payout.
A retirement leaves the local balances untouched. Reconstruct them from
the wallet changes once, without executing another asset operation.
Agreement on the mapped keys does not require the map to contain every
recipient. Conservation of the full supply in this view does.
-/
namespace SoraSwap.NativeBridgeSnapshot
open Iroha Iroha.Isi.Governance Iroha.Isi.Governance.Sccp
open NativeBridgeBatch (Mandate Observation)
open NativeBridgeLink (Registry)
open NativeBridgeReserve (Receipt)
open NativeBridgeCredits (key credit debit)
open BridgeClaims (units net feeUnits)
open BridgeRetirement (Book)
open NativeScale (Matches)
set_option Elab.async false

variable {P : Type} {n : Nat} {b : Registry n} {e : Env P}
  {v : World (State P)} {s t : Book n} {m : Mandate n} {o : Observation P n}

def refresh (b : Registry n) (e : Env P) (m : Mandate n) (l : SoraSwap.Ledger.State n) :=
  {l with balance := fun a i =>
    let k := b.layout.key a i
    l.balance a i + credit e m k - debit e m k}

def indices (b : Registry n) := (List.finRange n).map (b.layout.key b.xor)

def counted (b : Registry n) (e : Env P) (m : Mandate n) :=
  ((indices b).map (credit e m)).sum

def Covered (b : Registry n) (e : Env P) (m : Mandate n) :=
  (0 < net m.permit.payout → key e m.network m.beneficiary ∈ indices b) ∧
  (0 < feeUnits m.permit.payout → ∃ a, m.sink = some a ∧ key e m.network a ∈ indices b)

theorem matched (h : Receipt b e v s t m o)
    (before : Matches b.layout s.cash.ledger o.prior.ledger) :
    Matches b.layout (refresh b e m t.cash.ledger) o.later.ledger := by
  rw [h.localCall.balances]
  constructor
  · intro a
    rw [NativeBridgeCredits.spec h.native h.exactPlans]
    exact before.spec a
  · intro a
    rw [h.native.supply]
    exact before.supply a
  · intro a i
    simp only [refresh,← before.balances,← h.wallet,Nat.add_sub_cancel]

theorem unchanged (h : Receipt b e v s t m o)
    (before : Matches b.layout s.cash.ledger o.prior.ledger)
    {a : SoraSwap.Ledger.Asset} (other : a ≠ b.xor) :
    (refresh b e m t.cash.ledger).balance a = s.cash.ledger.balance a := by
  funext i
  have apart (x : AccountId) : b.layout.key a i ≠ key e m.network x := by
    intro same
    apply other
    apply b.layout.distinct
    rw [← b.layout.definition a i,same]
    exact NativeBridgeLink.pays h.assigned
  rw [← (matched h before).balances,← before.balances]
  apply NativeBridgeCredits.unchanged h.native h.exactPlans (apart _) (apart _)
  intro paid
  obtain ⟨x,_,eq⟩ := Option.map_eq_some_iff.mp paid
  exact apart x eq.symm

theorem distinct (b : Registry n) : (indices b).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simp only [indices,List.getElem_map,List.getElem_finRange]
  intro eq
  exact (Nat.ne_of_lt lt) (congrArg Fin.val (b.layout.separated eq))

private theorem pulse (xs : List AssetKey) (k : AssetKey) (q : Nat) (nd : xs.Nodup) :
    (xs.map fun x => if x = k then q else 0).sum = if k ∈ xs then q else 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,List.sum_cons,ih tail,List.mem_cons]
    by_cases hit : a = k
    · subst a; simp [fresh]
    · simp [hit,Ne.symm hit]

private theorem sum_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem gross (h : Receipt b e v s t m o) :
    ((indices b).map (debit e m)).sum = units m.permit.payout := by
  have mem : key e m.network m.escrow ∈ indices b :=
    List.mem_map.mpr ⟨m.permit.vault,List.mem_finRange _,h.binding.account⟩
  unfold NativeBridgeCredits.debit
  rw [pulse _ _ _ (distinct b),if_pos mem]

theorem balance (h : Receipt b e v s t m o)
    (before : Matches b.layout s.cash.ledger o.prior.ledger) :
    ((List.finRange n).map ((refresh b e m t.cash.ledger).balance b.xor)).sum +
      units m.permit.payout =
    ((List.finRange n).map (s.cash.ledger.balance b.xor)).sum + counted b e m := by
  have each (i : Fin n) :
      (refresh b e m t.cash.ledger).balance b.xor i + debit e m (b.layout.key b.xor i) =
      s.cash.ledger.balance b.xor i + credit e m (b.layout.key b.xor i) := by
    rw [← (matched h before).balances,← before.balances]
    exact h.wallet _
  have eq := congrArg (fun f => ((List.finRange n).map f).sum) (funext each)
  dsimp only at eq
  rw [sum_add,sum_add] at eq
  rw [← gross h]
  simpa only [counted,indices,List.map_map,Function.comp_def] using eq

theorem backed_iff (h : Receipt b e v s t m o)
    (before : Matches b.layout s.cash.ledger o.prior.ledger)
    (safe : SoraSwap.Ledger.Backed s.cash.ledger) :
    SoraSwap.Ledger.Backed (refresh b e m t.cash.ledger) ↔
      counted b e m = units m.permit.payout := by
  have eq := balance h before
  have supply : (refresh b e m t.cash.ledger).supply = s.cash.ledger.supply := by
    rw [h.localCall.balances]; rfl
  rw [safe] at eq
  constructor
  · intro after
    rw [after,supply] at eq
    exact (Nat.add_left_cancel eq).symm
  · intro all a
    rw [supply]
    by_cases same : a = b.xor
    · rw [all] at eq
      rw [same]
      exact Nat.add_right_cancel eq
    · rw [unchanged h before same,safe]

theorem credits (b : Registry n) (e : Env P) (m : Mandate n) :
    counted b e m =
      (if key e m.network m.beneficiary ∈ indices b then net m.permit.payout else 0) +
      match m.sink with
      | none => 0
      | some a => if key e m.network a ∈ indices b then feeUnits m.permit.payout else 0 := by
  unfold counted NativeBridgeCredits.credit
  rw [sum_add,pulse _ _ _ (distinct b)]
  congr 1
  cases m.sink with
  | none =>
    simp only [Option.map_none,reduceCtorEq,if_false]
    generalize indices b = xs
    induction xs <;> simp_all
  | some a =>
    simp only [Option.map_some,Option.some.injEq]
    simpa only [eq_comm] using pulse (indices b) (key e m.network a) (feeUnits m.permit.payout) (distinct b)

/-- Requiring membership only for positive legs also covers a full fee,
    no fee and coincident payout accounts. -/
theorem coverage (b : Registry n) (e : Env P) (m : Mandate n) :
    counted b e m = units m.permit.payout ↔ Covered b e m := by
  rw [credits,← BridgeClaims.split]
  unfold Covered
  cases m.sink with
  | none =>
    by_cases user : key e m.network m.beneficiary ∈ indices b <;> simp [user] <;> omega
  | some a =>
    by_cases user : key e m.network m.beneficiary ∈ indices b <;>
      by_cases fee : key e m.network a ∈ indices b <;> simp [user,fee] <;> omega

theorem covered_iff (h : Receipt b e v s t m o)
    (before : Matches b.layout s.cash.ledger o.prior.ledger)
    (safe : SoraSwap.Ledger.Backed s.cash.ledger) :
    SoraSwap.Ledger.Backed (refresh b e m t.cash.ledger) ↔ Covered b e m :=
  (backed_iff h before safe).trans (coverage b e m)

end SoraSwap.NativeBridgeSnapshot

open Lean in
run_elab do
  for name in #[
      `SoraSwap.NativeBridgeSnapshot.matched,
      `SoraSwap.NativeBridgeSnapshot.unchanged,
      `SoraSwap.NativeBridgeSnapshot.distinct,
      `SoraSwap.NativeBridgeSnapshot.gross,
      `SoraSwap.NativeBridgeSnapshot.balance,
      `SoraSwap.NativeBridgeSnapshot.backed_iff,
      `SoraSwap.NativeBridgeSnapshot.credits,
      `SoraSwap.NativeBridgeSnapshot.coverage,
      `SoraSwap.NativeBridgeSnapshot.covered_iff] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"
