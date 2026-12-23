/- SPDX-License-Identifier: Apache-2.0 -/
import C10ProfileEvent
import C10PrincipalDenial

/-! Synthetic cover request with a second key and a read-only login.
The executable checks use the fixture codecs from PrincipalPayment.
The signed cover network is distinct from the pinned release network. -/
namespace ProfileFixture

open SoraSwap
open CoverPayment (delivery chain)
open PrincipalPayment (start finish reduced selected profiles)
open WireCover (receipt)
open AttemptExamples (retry)
open SignedExample (network)
open ProfileGuard (Registry)
open SerialFixture (policy)
open NativeOwnerRules (Encoding)
open NativeC10Consent (Users)
set_option Elab.async false
set_option maxRecDepth 65536

def active := ProfileHistory.name delivery.sent

def registry : Registry :=
  [(active,⟨some delivery.sent.call.secret,none⟩),
   ("idle",⟨some ("802620" ++ String.ofList (List.replicate 64 'a')),none⟩),
   ("reader",⟨none,some ("reader","fixture-password")⟩)]

def exposed : Registry :=
  ("unrelated",⟨none,some ("reader","contracts")⟩) :: registry

def run (ps : Registry) (opening : PrincipalCheckpoint.Checkpoint 2) :=
  ProfileSettlement.advance chain network CoverPayment.inputs profiles selected ps opening retry [receipt]

#guard (run registry start).isSome
#guard (run registry.tail start).isNone
#guard (run exposed start).isNone
#guard (run registry {start with tickets := [reduced]}).isNone
#guard (run registry finish).isNone

theorem paid (ok : (run registry start).isSome = true) :
    ProfileSettlement.Result chain network CoverPayment.inputs profiles selected registry
      start finish retry [receipt] := by
  obtain ⟨last,pass⟩ := Option.isSome_iff_exists.mp ok
  have original := (ProfileSettlement.accepted.mp pass).1
  have state := (PrincipalSettlement.accepted.mp original).2.2.2
  have same : last = finish := Option.some.inj (state.symm.trans PrincipalPayment.approved)
  subst last
  exact ProfileSettlement.sound checked PrincipalPayment.predictions (fun _ => rfl) PrincipalPayment.mapped pass

theorem blocked : run exposed start = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro last pass
  have all := (ProfileSettlement.accepted.mp pass).2
  have seen : SignerTimeline.Event.send (p := CoverPayment.users) 0 (.browser delivery) ∈ MultiSigner.events retry :=
    List.mem_cons_self
  have protectedRun := ProfileHistory.browser all seen
  have reg : ("unrelated",⟨none,some ("reader","contracts")⟩) ∈ exposed := List.mem_cons_self
  have h := protectedRun.2.1 _ _ reg (.plain Submission.callPath)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have clean := h.2 ("reader","contracts") rfl Submission.callPath List.mem_cons_self
    _ (List.infix_refl _) _ .literal "contracts"
    ⟨by decide,"contracts",.password (user := "reader") rfl,.inl rfl⟩
  exact clean (show List.IsInfix (ClientEcho.utf8 "contracts") Submission.callPath by decide +kernel)

theorem denied (enc : Encoding) (base : Users) (inputs : PrincipalAudit.Inputs WalletAdmission.directory) :
    ProfileEvent.release (policy enc base) PrincipalDenial.env inputs []
      PrincipalDenial.start [PrincipalDenial.page] [] = some (PrincipalDenial.start,[]) := by
  exact PrincipalDenial.unchanged enc base inputs

theorem approvedEmpty (enc : Encoding) (base : Users) (inputs : PrincipalAudit.Inputs WalletAdmission.directory) :
    ProfileEvent.applyReview (policy enc base) PrincipalDenial.env inputs []
      PrincipalDenial.start [PrincipalDenial.page] [] = (PrincipalDenial.start,some []) := by
  exact ProfileEvent.applied.mpr (denied enc base inputs)

def readOnly : Registry := [("idle",⟨none,some ("reader","AA")⟩)]
def noKeys : PrincipalPrivacy.Selection := ⟨id,⟨id,id,id⟩,⟨none,none,[]⟩,[],[]⟩

set_option maxHeartbeats 50000000 in
theorem oneByte : ProfileExposure.permits noKeys readOnly [65] = true := by decide +kernel

theorem repeated :
    ProfileOutputs.check (SettlementPrivacy.server noKeys readOnly) profiles
      ([] : List (SerialGate.Entry CoverPayment.users 2)) [none,none] [65] = false := by
  have member : ("idle",⟨none,some ("reader","AA")⟩) ∈ readOnly := List.mem_cons_self
  apply ProfileOutputs.refused (user := "reader") (pass := "AA") (block := [65,65])
    member rfl (by decide)
  · exact ProfileExposure.sequence_iff.mpr (.inr (.inl List.mem_cons_self))
  · exact List.infix_refl _

theorem split :
    ProfileExposure.audit noKeys readOnly [65] [[65]] = false := by
  have mem : ("idle",⟨none,some ("reader","AA")⟩) ∈ readOnly := List.mem_cons_self
  apply ProfileExposure.reject (user := "reader") (pass := "AA") (block := [65,65]) mem rfl (by decide)
  · exact ProfileExposure.sequence_iff.mpr (.inr (.inr ⟨_,List.mem_cons_self,rfl⟩))
  · exact List.infix_refl _

open Lean in
run_elab do
  for name in #[`ProfileFixture.paid,
      `ProfileFixture.blocked,
      `ProfileFixture.denied,
      `ProfileFixture.approvedEmpty,
      `ProfileFixture.oneByte,
      `ProfileFixture.repeated,
      `ProfileFixture.split] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end ProfileFixture
