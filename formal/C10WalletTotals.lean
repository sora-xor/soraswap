/- SPDX-License-Identifier: Apache-2.0 -/
import C10UserLegs

/-! For any asset key, test each debit against the ledger immediately before
that event, including auxiliary events and relocations. A key with no debits
retains its opening balance and every credit. -/
namespace WalletTotals
open SoraSwap
open NativePosting (Tagged Reconciled full)
open Native (debit credit total)
open NativeC10Debits (outgoing)
set_option Elab.async false

variable {start finish : Iroha.Ledger} {key : Iroha.AssetKey} {ts : List Tagged}

theorem empty (path : Reconciled start ts finish)
    (free : ∀ (left : List Tagged) (flag : Bool) (e : Iroha.LedgerEvent)
      (right : List Tagged) (u : Iroha.Ledger), ts = left ++ (flag,e) :: right →
      Iroha.replay (full left) start = .ok u → debit u key e = 0) :
    outgoing key start (full ts) = [] := by
  have run := path.replayed
  clear path
  induction ts generalizing start with
  | nil => rfl
  | cons pair ts ih =>
    obtain ⟨flag,e⟩ := pair
    obtain ⟨mid,step,rest⟩ := Iroha.replay_cons_ok run
    have zero := free [] flag e ts start rfl rfl
    change outgoing key start (e :: full ts) = []
    simp only [outgoing,step,zero,Nat.lt_irrefl,↓reduceIte]
    refine ih ?_ rest
    intro left tag x right u split before
    apply free ((flag,e) :: left) tag x right u (by rw [split]; rfl)
    change Iroha.replay (e :: full left) start = .ok u
    simp only [Iroha.replay,step,before]

theorem balance (path : Reconciled start ts finish)
    (free : ∀ (left : List Tagged) (flag : Bool) (e : Iroha.LedgerEvent)
      (right : List Tagged) (u : Iroha.Ledger), ts = left ++ (flag,e) :: right →
      Iroha.replay (full left) start = .ok u → debit u key e = 0) :
    total debit key start (full ts) = 0 ∧
    finish.amount key = start.amount key + total credit key start (full ts) := by
  obtain ⟨_,_,_,zero⟩ := NativeC10Debits.noLoss path.replayed (path.keeps key.definition)
    (empty path free) (List.append_nil (full ts)).symm
  refine ⟨zero,?_⟩
  simpa only [zero,Nat.add_zero] using Native.exact_trace key path.replayed (path.keeps _)

open Lean in
run_elab do
  for name in #[`WalletTotals.empty, `WalletTotals.balance] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WalletTotals
