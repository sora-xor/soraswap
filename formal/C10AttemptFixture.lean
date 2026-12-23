/- SPDX-License-Identifier: Apache-2.0 -/
import C10AttemptExamples
import C10AttemptSecurity
import C10WalletAdmission

namespace AttemptFixture
open SoraSwap
open MultiSigner (Step events ledger)
open CoverPayment (opening modelCodecs localCredentials invoke)
open AttemptExamples (deny)
open WalletAdmission (inactive directory)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open WalletBalance (policy)
open ClientIdentity (Canonical NoOverrides)
open WireList (Capture)
open AttemptGate (release)
set_option Elab.async false

def client : ClientIdentity.Request :=
  ⟨ClientIdentity.Source.taira.chain,some ClientIdentity.Source.taira.network,none,
    ⟨.text "taira",.number 369⟩⟩

def clear : ClientIdentity.Present := fun _ => false

def refused : List (Step directory 2) := [.invoke (invoke deny)]

def inspect (enc : Encoding) (base : Users) (xs : List (Step directory 2)) (vs : List Capture) :=
  release clear client enc (policy enc base inactive [1,2] []) opening xs
    modelCodecs localCredentials [1,2] [] [] [] [] vs

theorem canonical : Canonical clear client := by
  exact ⟨⟨rfl,rfl⟩,rfl,.inl ⟨rfl,rfl⟩,.inr ⟨rfl,.inr (.inr rfl)⟩⟩

private theorem idleGate {n : Nat} {p : SignerTimeline.Population}
    {enc : Encoding} {guard : Users} {s : Ledger.State n} {forms : ResponseTokens.Codecs}
    {secrets : ClientEcho.Credentials} {idle : List Nat}
    (old : WalletScreen.release enc guard s ([] : List (Step p n)) forms secrets idle [] [] [] [] =
      some []) :
    release clear client enc guard s ([] : List (Step p n)) forms secrets idle [] [] [] [] [] = some [] := by
  have screens := (WalletScreen.accepted.mp old).2.2 [] List.mem_cons_self
  have guarded := (WriterCredentials.accepted.mp (WalletScreen.accepted.mp old).1).2.2 [] List.mem_cons_self
  have audit : WirePrivacy.audit ([] : List (SignerTimeline.Event p)) forms secrets idle [] [] [] [] [] [] =
      true := by
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨guarded.1,rfl⟩,
      Bool.and_eq_true_iff.mpr ⟨screens.1,rfl⟩⟩
  exact AttemptGate.accepted.mpr ⟨WireTaira.accepted.mpr ⟨old,canonical,rfl,rfl,audit,audit⟩,rfl,rfl⟩

theorem quiet (enc : Encoding) (base : Users) : inspect enc base inactive [] = some [] := by
  exact idleGate (p := directory) (WalletAdmission.accepted enc base)

/-- An empty response confirms that the modeled history has no payments.
The denied call has no successful receipt. -/
theorem denied (enc : Encoding) (base : Users) :
    ledger opening refused = opening ∧ PostedHistory.posted opening refused = [] ∧
    inspect enc base refused [] = some [] ∧
    ∀ cap, inspect enc base refused [cap] = none := by
  have reject : FirstRejection.At deny opening (invoke deny).inv.ops 0 GuestCover.payment.op opening :=
    ⟨rfl,rfl,.inl rfl⟩
  have same : AttemptRollback.Same opening refused inactive :=
    AttemptRollback.failed (left := []) (right := []) (c := invoke deny) reject
  refine ⟨same.balances,same.orders,?_,fun _ => ?_⟩
  · unfold inspect
    rw [AttemptGate.congruent same]
    exact quiet enc base
  · unfold inspect
    apply AttemptGate.missing
    rw [same.orders]
    exact Nat.zero_ne_add_one _

theorem sensitive (enc : Encoding) (base : Users) (id : Nat) (vs : List Capture) :
    inspect enc base (refused ++ [.observe (.exposeKey id)]) vs = none ∧
    inspect enc base (.observe (.exposePassword id) :: refused) vs = none := by
  unfold inspect
  constructor
  · apply AttemptGate.exposed
    exact .inl ⟨id,List.mem_cons_self⟩
  · apply AttemptGate.exposed
    exact .inr (.inl ⟨id,List.mem_cons_self⟩)

open Lean in
run_elab do
  for name in #[`AttemptFixture.canonical,
      `AttemptFixture.quiet,
      `AttemptFixture.denied,
      `AttemptFixture.sensitive] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end AttemptFixture
