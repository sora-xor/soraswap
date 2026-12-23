/- SPDX-License-Identifier: Apache-2.0 -/
import C10WireExamples
import C10WireTrace

namespace WireCover
open SoraSwap
open CoverPayment (users delivery sent steps accepted invoke chain)
open SignedExample (network)
open WireList (verify capture project)
open PostedHistory (batch posted)
open WireTrace (trace)
open MultiSigner (events)
open Ledger (State Admit)
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 120000

def receipt := capture delivery

private theorem single {p : SignerTimeline.Population}
    {b : PostedHistory.Batch 2} {v : WireList.Capture} {j : Nat} {req : CanonicalRequest.Accepted}
    {d : BrowserSubmission.Delivery (p.context j)}
    (tag : b.tag = some (j,req.val)) :
    trace [SignerTimeline.Event.send j (.browser d)] [b] [v] = true ↔ capture d = v := by
  simp [trace,WireTrace.logged,tag,WireTrace.extract,WireTrace.equal_iff]

private theorem bytes {ctx : SignedCalls.Context} (d : BrowserSubmission.Delivery ctx) :
    d.sent.req.body = (capture d).body := by
  rfl

private theorem one {p : SignerTimeline.Population} {net : RequestSigning.Projection.Network}
    {b : PostedHistory.Batch 2} {v : WireList.Capture} {j : Nat} {req : CanonicalRequest.Accepted}
    (tag : b.tag = some (j,req.val)) :
    verify chain net (project p) [b] [v] = true ↔ req.val.body = v.body ∧
      WireCheck.check chain net p.blake (p.sha j) (p.verification j) req.val v.frame = true := by
  rw [verify,verify,Bool.and_true]
  exact WireList.tagged tag

theorem approved (allow : Admit 2) :
    verify chain network (project users) [batch (invoke allow)] [receipt] = true ∧
    trace (events (steps allow)) [batch (invoke allow)] [receipt] = true := by
  have tag : (batch (invoke allow)).tag = some (0,accepted.val) := rfl
  rw [CoverPayment.release]
  exact ⟨(one (p := users) (net := network) (v := receipt) tag).mpr ⟨bytes delivery,WireExamples.verified⟩,(single (p := users) (d := delivery) tag).mpr rfl⟩

theorem postedPayment (s : State 2) (allow : Admit 2)
    (ok : (Ledger.run allow s [GuestCover.payment.op]).isSome = true) :
    verify chain network (project users) (posted s (steps allow)) [receipt] = true ∧
    trace (events (steps allow)) (posted s (steps allow)) [receipt] = true := by
  rw [CoverPayment.history,ite_eq_left ok]
  exact approved allow

theorem rejectedPayment (s : State 2) (allow : Admit 2)
    (bad : (Ledger.run allow s [GuestCover.payment.op]).isSome = false) :
    verify chain network (project users) (posted s (steps allow)) [receipt] = false := by
  rw [CoverPayment.history,ite_eq_right (by simp [bad])]
  rfl

theorem forged (allow : Admit 2) (alt : WireList.Capture)
    (change : alt.frame.headers.signature ≠ receipt.frame.headers.signature) :
    trace (events (steps allow)) [batch (invoke allow)] [alt] = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  rw [CoverPayment.release] at ok
  have tag : (batch (invoke allow)).tag = some (0,accepted.val) := rfl
  have eq : receipt = alt := (single (p := users) (d := delivery) tag).mp ok
  exact change (congrArg (fun x : WireList.Capture => x.frame.headers.signature) eq.symm)

theorem duplicate (allow : Admit 2) :
    verify chain network (project users) [batch (invoke allow)] [receipt,receipt] = false := by
  exact WireOrder.count (by simp)

open Lean in
run_elab do
  for name in #[`WireCover.approved,
      `WireCover.postedPayment,
      `WireCover.rejectedPayment,
      `WireCover.forged,
      `WireCover.duplicate] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WireCover
