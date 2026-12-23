/- SPDX-License-Identifier: Apache-2.0 -/
import C10WalletDisclosure
import SoraSwap.WireCheck

/-! Reuse both verified signatures from the cover fixture. Its synthetic
network differs from Taira even though the account discriminant is 369. -/
namespace WireExamples
open SoraSwap
open CoverPayment (delivery accepted chain)
open SignedExample (pk network blake sha)
open WireCheck (View view check)
set_option Elab.async false

def wire := view delivery

theorem verified : check chain network blake sha pk accepted.val wire = true := by
  obtain ⟨_,bound⟩ := BrowserSubmission.submitted delivery
  have proof := bound.evidence
  apply WireCheck.accepted.mpr
  refine ⟨?_,?_,?_,CoverPayment.signed⟩
  · apply decide_eq_true
    exact ⟨congrArg CanonicalRequest.Request.network CoverPayment.http,rfl⟩
  · apply decide_eq_true
    obtain ⟨header,field⟩ := WireSpelling.canonical delivery.sent
    refine ⟨rfl,?_,field,header,(WireAuthority.headers proof).2.2⟩
    rw [accepted,CoverPayment.decoded]
    rfl
  · apply decide_eq_true
    refine ⟨proof.route.1,proof.route.2.1,proof.route.2.2,bound.address,?_,bound.entry,
      bound.transaction,proof.freshnessFields⟩
    rw [accepted,CoverPayment.decoded]
    rfl

theorem wrongChain : check 753 network blake sha pk accepted.val wire = false := by
  rw [Bool.eq_false_iff]
  intro ok
  exact (by decide : chain ≠ 753) (WireCheck.unique verified ok).1

theorem wrongNetwork :
    check chain WireNetwork.taira blake sha pk accepted.val wire = false := by
  rw [Bool.eq_false_iff]
  intro ok
  have first := congrArg (fun n => n.bytes.head?) (WireCheck.unique verified ok).2.1
  exact (by decide : some (51 : UInt8) ≠ some 0x82) first

theorem mismatch (v : View) (changed : ¬ (
    wire.network = v.network ∧ wire.account = v.account ∧ wire.address = v.address ∧
    wire.entry = v.entry ∧ wire.payload = v.payload ∧
    wire.headers.publicKey = v.headers.publicKey ∧ wire.headers.account = v.headers.account ∧
    wire.headers.timestamp = v.headers.timestamp ∧ wire.headers.nonce = v.headers.nonce)) :
    check chain network blake sha pk accepted.val v = false := by
  rw [Bool.eq_false_iff]
  exact fun ok => changed (WireCheck.unique verified ok).2.2.2

theorem swapped :
    check chain network blake sha pk accepted.val {wire with address := SignedExample.address} =
      false := by
  apply mismatch
  rintro ⟨_,_,eq,_⟩
  exact (by decide : CoverPayment.address ≠ SignedExample.address) eq

theorem spelling :
    check chain network blake sha pk accepted.val
      {wire with headers.publicKey := wire.headers.publicKey ++ " "} = false ∧
    check chain network blake sha pk accepted.val
      {wire with headers.account := wire.headers.account ++ " "} = false := by
  have extra (s : String) : s ≠ s ++ " " := by
    intro eq
    have len := congrArg String.length eq
    simp at len
  constructor <;> apply mismatch
  · rintro ⟨_,_,_,_,_,eq,_⟩
    exact extra _ eq
  · rintro ⟨_,_,_,_,_,_,eq,_⟩
    exact extra _ eq

theorem freshness :
    check chain network blake sha pk accepted.val
      {wire with headers.timestamp := 48 :: wire.headers.timestamp} = false ∧
    check chain network blake sha pk accepted.val
      {wire with headers.nonce := 65 :: wire.headers.nonce} = false := by
  constructor <;> apply mismatch
  · rintro ⟨_,_,_,_,_,_,_,eq,_⟩
    exact List.ne_cons_self eq
  · rintro ⟨_,_,_,_,_,_,_,_,eq⟩
    exact List.ne_cons_self eq

open Lean in
run_elab do
  for name in #[`WireExamples.verified,
      `WireExamples.wrongChain,
      `WireExamples.wrongNetwork,
      `WireExamples.mismatch,
      `WireExamples.swapped,
      `WireExamples.spelling,
      `WireExamples.freshness] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WireExamples
