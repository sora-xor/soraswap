/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverInspection
import NativeC10AccountStream

namespace CoverAccounts
open SoraSwap
open CoverPayment
open GuestCover (guest seed payment senderId observation)
open GuestPrices (fees queue)
open GuestChildren (env)
open InspectFixture (tx audit)
open IdentifierSamples (profile)
open NativeC10AccountOutput (check accounts patterns rejected)
open CodeC10PrincipalChecks (user)
open CodeC10PriceSchedule (production)
open SigningFiles (Bytes)
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
set_option autoImplicit false
set_option exponentiation.threshold 512

theorem clean : check profile chain names modelCodecs [payment.op] shown = true := by
  decide +kernel

theorem payload (left right : Bytes) :
    check profile chain names modelCodecs [payment.op]
      (left ++ AccountHeader.identifier SignedExample.pk.val ++ right) = false := by
  let bs := AccountHeader.identifier SignedExample.pk.val
  apply rejected (who := 0) (bs := bs) (o := payment.op) (needle := bs)
    (part := bs) (view := bs) List.mem_cons_self (by decide +kernel)
    (by decide +kernel) rfl List.mem_cons_self _ .literal (by simp)
  exact ⟨left,right,rfl⟩

theorem envelope (left right : Bytes) :
    check profile chain names modelCodecs [payment.op]
      (left ++ IdentifierFrame.envelope (user 18) ++ right) = false := by
  let wire := IdentifierFrame.envelope (user 18)
  apply rejected (who := 1) (bs := [4,1] ++ List.replicate 48 18) (o := payment.op)
    (needle := wire) (part := wire) (view := wire) List.mem_cons_self (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (List.mem_cons_of_mem _ List.mem_cons_self)
    _ .literal (by simp)
  exact ⟨left,right,rfl⟩

theorem printed (left right : Bytes) :
    check profile chain names modelCodecs [payment.op]
      (left ++ ClientEcho.utf8 (names.account 1) ++ right) = false := by
  let text := names.account 1
  apply Bool.eq_false_iff.mpr
  intro accepted
  have hide := NativeC10AccountOutput.excluded (NativeC10AccountOutput.checked.mp accepted)
    (o := payment.op) (who := 1) List.mem_cons_self (by decide +kernel)
    (s := text) (by decide +kernel) (.inl rfl) (part := ClientEcho.utf8 text)
    ⟨left,right,rfl⟩ .literal (piece := ClientEcho.utf8 text) (by simp)
  exact hide (by simp)

theorem malformed :
    check profile chain {names with account := fun _ => ""} modelCodecs [payment.op] shown =
      false := by decide +kernel

theorem published {codes : List Nat} {ctx : NativeC10Registry.Context}
    {hist : NativeC10Controller.History} {states : NativeC10Registry.Capture}
    {i : NativeC10Authority.Invocation} {enc : NativeOwnerRules.Encoding}
    {layout : NativeScale.Layout 2} {protect : NativeC10Consent.Users}
    {limit : NativeC10Consent.Limits} {strict : Bool} {d : NativeC10Routing.Domains}
    {w : NativeProgram.Store} {v : NativeC10Privacy.View 2} (caller : 0 = i.caller.id)
    (gate : NativeC10JournalReceipt.check env.files codes env.table ctx hist states i enc chain layout
      protect limit strict d w catalog (production fees) queue names literals guest output.principals
      (run opening authorize) [host observation] v = true) :
    NativeC10AccountOutput.publish profile seed env codes ctx hist states i enc chain layout
      protect limit strict d w catalog fees queue names literals 1 [] [] [] [] [reading]
      tx [observation] v auditPlan audit = some shown := by
  apply NativeC10AccountOutput.accepted.mpr
  refine ⟨InspectFixture.published caller gate,?_⟩
  have ops : CodeC10Exposure.ops (NativeC10ReceiptOutput.recorded tx [observation]) =
      [payment.op] := ordered inventory observation paid
  rw [ops]
  exact NativeC10AccountOutput.checked.mp clean

-- The two halves pass separately. Scanning the complete response catches
-- the sender identifier even when the read boundary falls in its middle.
theorem splitPayload :
    let bs := AccountHeader.identifier SignedExample.pk.val
    check profile chain names modelCodecs [payment.op] (bs.take 25) = true ∧
    check profile chain names modelCodecs [payment.op] (bs.drop 25) = true ∧
    check profile chain names modelCodecs [payment.op] (bs.take 25 ++ bs.drop 25) = false := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rw [List.take_append_drop]
  simpa only [List.nil_append,List.append_nil] using payload [] []

theorem singleton :
    NativeC10AccountStream.verify
      [NativeC10AccountStream.entry profile chain names 1 tx [host observation] outputReceipt.2
        auditPlan shown none] auditPlan.reads = some shown := by
  apply NativeC10AccountStream.singleton InspectFixture.rendered
  · have eq : CodeC10Exposure.ops (tx.record [host observation]) = [payment.op] :=
      ordered inventory observation paid
    rw [eq]
    exact NativeC10AccountOutput.checked.mp clean
  · intro tag vs seen
    cases Option.some.inj (seen.symm.trans (restoredFields paid))
    exact .inl (by decide +kernel)

open Lean in
run_elab do
  for name in #[`CoverAccounts.clean, `CoverAccounts.payload, `CoverAccounts.envelope,
      `CoverAccounts.printed, `CoverAccounts.malformed, `CoverAccounts.published,
      `CoverAccounts.splitPayload, `CoverAccounts.singleton] do
    unless (← getConstInfo name).isTheorem do throwError "expected a theorem for {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end CoverAccounts
