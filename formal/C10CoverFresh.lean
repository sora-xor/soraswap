/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverDisclosure
import NativeC10Fresh

/-! Freshness is a separate test of the posted history. A valid signature
and two successful ledger steps cannot justify posting a request twice. -/
namespace CoverPayment
open SoraSwap
open GuestCover (payment)
open PostedHistory (posted batch Batch)
open NativeC10Fresh (accounts fresh verify)
open NativeOwnerRules (Encoding)
open Ledger (State Admit)
set_option maxRecDepth 6000
set_option Elab.async false
set_option maxHeartbeats 1200000

variable {s t u : State 2} {allow other : Admit 2}

private theorem shared (ok : Ledger.run allow s [payment.op] = some t) :
    SharedCheck.accepted s (steps allow) = true := by
  rw [SharedCheck.accepted,history,ok,Option.isSome_some,ite_eq_left rfl,SharedCheck.check_iff]
  refine ⟨?_,by simp,by simp⟩
  intro b mem
  obtain rfl := List.mem_singleton.mp mem
  refine ⟨0,accepted.val,rfl,?_,?_⟩
  · intro j hit
    change SignerAudit.Input.exposure j ∈
      [.release 0 accepted.val true,.invoke (invoke allow)] at hit
    simp at hit
  · intro j r browser hit _ _
    change SignerAudit.Input.release j r browser ∈
      [.release 0 accepted.val true,.invoke (invoke allow)] at hit
    simp at hit
    exact ⟨hit.2.2,hit.2.1⟩

theorem once (enc : Encoding) (ok : Ledger.run allow s [payment.op] = some t) :
    verify enc s (steps allow) = true := by
  rw [verify,shared ok,history,ok,Option.isSome_some,ite_eq_left rfl]
  simp [fresh]

theorem duplicate (enc : Encoding) {xs : List (MultiSigner.Step users 2)}
    {before middle after : List (Batch 2)}
    (order : posted s xs = before ++ batch (invoke allow) ::
      (middle ++ batch (invoke other) :: after)) :
    verify enc s xs = false := by
  apply Bool.eq_false_iff.mpr
  intro valid
  have seen := (Bool.and_eq_true_iff.mp valid).2
  have same : (batch (invoke allow)).tag = some (0,accepted.val) := rfl
  exact (NativeC10Fresh.different seen order same (j := 0) (k := 0)
    (y := accepted.val) rfl rfl).1 rfl

theorem repeated (enc : Encoding) (first : Ledger.run allow s [payment.op] = some t)
    (second : Ledger.run other t [payment.op] = some u) :
    verify enc s (steps allow) = true ∧ verify enc t (steps other) = true ∧
    verify enc s (steps allow ++ steps other) = false := by
  refine ⟨once enc first,once enc second,duplicate (allow := allow) (other := other)
    (before := []) (middle := []) (after := []) enc ?_⟩
  rw [PostedHistory.append,postedLedger first,history,history,first,second]
  rfl

-- Two payments fit in this backed state, so a refusal by the history
-- check cannot be attributed to insufficient funds.
def twice : State 2 :=
  ⟨opening.policy,fun a => 2 * opening.supply a,fun a i => 2 * opening.balance a i⟩

theorem twiceBacked : Ledger.Backed twice := by
  intro coin
  have h := openingBacked coin
  rw [show List.finRange 2 = [0,1] by decide] at h ⊢
  simp only [twice,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h ⊢
  omega

theorem oneUse (enc : Encoding) :
    ∃ t u, ReviewedPayment authorize twice t ∧ ReviewedPayment authorize t u ∧
      Ledger.Backed u ∧ verify enc twice (steps authorize) = true ∧
      verify enc t (steps authorize) = true ∧
      verify enc twice (steps authorize ++ steps authorize) = false := by
  obtain ⟨t,one⟩ := admission (s := twice) (allow := authorize)
    ((onlyPayment _ _).mpr rfl) (by decide) (by decide)
  have state := ensures one
  obtain ⟨u,two⟩ := admission (s := t) (allow := authorize)
    ((onlyPayment _ _).mpr rfl) (by rw [state.policies]; decide)
    (by rw [state.balances]; decide)
  exact ⟨t,u,full one,full two,(ensures two).backed (state.backed twiceBacked),repeated enc one two⟩

open Lean in
run_elab do
  for name in #[`CoverPayment.oneUse, `CoverPayment.duplicate] do
    unless (← getConstInfo name).isTheorem do throwError "expected a theorem for {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end CoverPayment
