/- SPDX-License-Identifier: Apache-2.0 -/
import C10WalletBalance

/-! Extract the source of each positive principal debit in order. This
counts self-transfers and repeated burns, even if later fully refunded. -/
namespace WalletSources
open SoraSwap
open NativeScale (Layout)
open NativeWallet (paid)
open Iroha (AssetKey)
set_option Elab.async false

variable {n : Nat} {m : Layout n} {ops : List (Ledger.Op n)} {key : AssetKey}

def source (m : Layout n) (op : Ledger.Op n) : Option AssetKey :=
  match op.action with
  | .transfer i _ q | .burn i q => if 0 < q then some (m.key op.asset i) else none
  | .registerOnce | .mint .. => none

def sources (m : Layout n) (ops : List (Ledger.Op n)) : List AssetKey :=
  ops.filterMap (source m)

theorem append (m : Layout n) (xs ys : List (Ledger.Op n)) :
    sources m (xs ++ ys) = sources m xs ++ sources m ys := by
  exact List.filterMap_append

theorem positive {op : Ledger.Op n} :
    source m op = some key ↔ 0 < paid key (m.event op) := by
  obtain ⟨a,act⟩ := op
  cases act with
  | transfer i j q | burn i q =>
    by_cases same : key = m.key a i <;> simp [source,Layout.event,paid,same,eq_comm,Nat.pos_iff_ne_zero]
  | registerOnce | mint => simp [source,Layout.event,paid]

theorem mem : key ∈ sources m ops ↔ ∃ e ∈ ops.map m.event, 0 < paid key e := by
  rw [sources,List.mem_filterMap]
  constructor
  · rintro ⟨op,hit,valid⟩
    exact ⟨_,List.mem_map_of_mem hit,positive.mp valid⟩
  · rintro ⟨e,hit,cost⟩
    obtain ⟨op,inside,rfl⟩ := List.mem_map.mp hit
    exact ⟨op,inside,positive.mpr cost⟩

theorem outside (absent : key ∉ sources m ops) :
    ∀ e ∈ ops.map m.event, paid key e = 0 := by
  intro e hit
  exact Nat.eq_zero_of_not_pos fun pos => absent (mem.mpr ⟨e,hit,pos⟩)

theorem unmapped (other : ∀ a i, m.key a i ≠ key) : key ∉ sources m ops := by
  intro hit
  obtain ⟨⟨a,act⟩,_,eq⟩ := List.mem_filterMap.mp hit
  cases act with
  | transfer i j q | burn i q => simp [source,other a i] at eq
  | registerOnce | mint => contradiction

theorem empty_iff :
    ((ops.map m.event).filter fun e => decide (0 < paid key e)) = [] ↔ key ∉ sources m ops := by
  rw [List.filter_eq_nil_iff,mem]
  simp only [decide_eq_true_eq,not_exists,not_and]

open Lean in
run_elab do
  for name in #[`WalletSources.append,
      `WalletSources.positive,
      `WalletSources.mem,
      `WalletSources.outside,
      `WalletSources.unmapped,
      `WalletSources.empty_iff] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WalletSources
