/- SPDX-License-Identifier: Apache-2.0 -/
import C10WirePayments

/-! Effects at a single principal event. The native numeric specification
checks quantity precision. The application controls issuance policy. -/
namespace WireEffects
open SoraSwap
open NativeScale (Layout Matches Ready)
open Native (debit credit)
open Iroha (LedgerEvent AssetKey AssetDefId)
set_option Elab.async false

variable {n : Nat} {layout : Layout n} {op : Ledger.Op n} {l z : Iroha.Ledger}

def Spec (layout : Layout n) (op : Ledger.Op n) (l z : Iroha.Ledger) : Prop :=
  match op.action with
  | .registerOnce => l.spec (layout.id op.asset) = none ∧
      z.spec (layout.id op.asset) = some (layout.spec op.asset)
  | .transfer _ _ q | .burn _ q | .mint _ q =>
      z.spec = l.spec ∧ ∃ spec, l.spec (layout.id op.asset) = some spec ∧ spec.admits q = true

structure Effect (layout : Layout n) (op : Ledger.Op n) (l z : Iroha.Ledger) : Prop where
  applied : (layout.event op).apply l = .ok z
  funded : ∀ k, debit l k (layout.event op) ≤ l.amount k
  balance : ∀ k, z.amount k + debit l k (layout.event op) = l.amount k + credit l k (layout.event op)
  mapped : ∀ i, debit l (layout.key op.asset i) (layout.event op) = Ledger.debit i op.action ∧
    credit l (layout.key op.asset i) (layout.event op) = Ledger.credit i op.action
  frame : ∀ k, k ∉ (layout.event op).touched → z.amount k = l.amount k
  burn : Ledger.destroyed op.action ≤ l.supply (layout.id op.asset)
  supply : z.supply (layout.id op.asset) + Ledger.destroyed op.action =
    l.supply (layout.id op.asset) + Ledger.issued op.action
  other : ∀ d, d ≠ layout.id op.asset → z.spec d = l.spec d ∧ z.supply d = l.supply d
  accounts : z.account = l.account
  ready : Ready layout l op
  spec : Spec layout op l z
  backed : ∀ ks, ks.Nodup → (∀ k ∈ (layout.event op).touched, k ∈ ks) → l.Backed ks → z.Backed ks

theorem metadata (step : (layout.event op).apply l = .ok z) :
    z.account = l.account ∧ Ready layout l op ∧ Spec layout op l z ∧
    ∀ d, d ≠ layout.id op.asset → z.spec d = l.spec d := by
  obtain ⟨a,act⟩ := op
  cases act with
  | registerOnce =>
    simp only [Layout.event,LedgerEvent.apply] at step
    split at step
    · contradiction
    · rename_i fresh
      cases step
      refine ⟨rfl,trivial,⟨?_,ite_eq_left rfl⟩,fun _ other => ite_eq_right other⟩
      simpa using fresh
  | transfer i j q =>
    obtain ⟨_,_,_,ready,quantity,_,spec,accounts,_⟩ := Iroha.Ledger.move_ok step
    rw [layout.definition] at quantity
    exact ⟨accounts,ready,⟨spec,quantity⟩,fun d _ => congrFun spec d⟩
  | mint j q =>
    obtain ⟨ready,quantity,spec,accounts,_⟩ := Iroha.Ledger.mint_ok step
    rw [layout.definition] at quantity
    exact ⟨accounts,ready,⟨spec,quantity⟩,fun d _ => congrFun spec d⟩
  | burn i q =>
    obtain ⟨_,_,_,quantity,spec,accounts,_⟩ := Iroha.Ledger.burn_ok step
    rw [layout.definition] at quantity
    exact ⟨accounts,trivial,⟨spec,quantity⟩,fun d _ => congrFun spec d⟩

theorem quantities (layout : Layout n) (op : Ledger.Op n) (d : AssetDefId) :
    (layout.event op).minted d = (if d = layout.id op.asset then Ledger.issued op.action else 0) ∧
    (layout.event op).burned d = (if d = layout.id op.asset then Ledger.destroyed op.action else 0) := by
  obtain ⟨a,act⟩ := op
  cases act <;> simp [Layout.event,LedgerEvent.minted,LedgerEvent.burned,Ledger.issued,
    Ledger.destroyed,layout.definition]

theorem effect (step : (layout.event op).apply l = .ok z) : Effect layout op l z := by
  have keeps (d : AssetDefId) : (layout.event op).retires d = false := by
    cases h : op.action <;> simp [Layout.event,h,LedgerEvent.retires]
  obtain ⟨accounts,ready,spec,other⟩ := metadata step
  have supply (d : AssetDefId) := Iroha.apply_supply step d (keeps d)
  refine ⟨step,fun k => (Native.exact_event k step (keeps _)).1,
    fun k => (Native.exact_event k step (keeps _)).2,?_,
    fun _ hit => Iroha.apply_frame step hit (keeps _),?_,?_,?_,accounts,ready,spec,
    fun _ => Iroha.apply_backed step⟩
  · intro i
    cases h : op.action <;>
      simp [Layout.event,h,debit,credit,Ledger.debit,Ledger.credit]
  · cases h : op.action <;> simp [Ledger.destroyed]
    rw [Layout.event,h] at step
    have enough := (Iroha.Ledger.burn_ok step).2.1
    rwa [layout.definition] at enough
  · simpa only [(quantities layout op _).1,(quantities layout op _).2,ite_true]
      using supply (layout.id op.asset)
  · intro d ne
    refine ⟨other d ne,?_⟩
    simpa only [(quantities layout op d).1,(quantities layout op d).2,ite_eq_right ne,Nat.add_zero]
      using supply d

theorem policy {s t : Ledger.State n} {auth : Ledger.Admit n}
    (actual : Effect layout op l z) (prior : Matches layout s l)
    (run : Ledger.step auth s op = some t) :
    Matches layout t z ∧ ∀ a, t.policy a =
      if a = op.asset then Ledger.nextPolicy (s.policy a) op.action else s.policy a := by
  refine ⟨(NativeScale.agree prior run actual.applied).1,?_⟩
  unfold Ledger.step at run
  split at run
  · cases run
    exact fun _ => rfl
  · contradiction

open Lean in
run_elab do
  for name in #[`WireEffects.metadata,
      `WireEffects.quantities,
      `WireEffects.effect,
      `WireEffects.policy] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WireEffects
