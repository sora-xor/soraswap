/- SPDX-License-Identifier: Apache-2.0 -/
import C10SerialFixture
import C10PrincipalEvent

/-! Uncommitted, untagged attempt with no signing claim. Preserve an
existing reservation and an unused approval across the failed grant. -/
namespace PrincipalDenial
open SoraSwap
open SerialFixture (policy prior)
open WalletAdmission (directory)
open NativeOwnerRules (Encoding)
open NativeC10Consent (Users)
open CoverPayment (invoke opening)
open PrincipalRelease (release)
open WireNetwork (taira)
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

def page : SerialGate.Entry directory 2 :=
  {SerialFixture.first with steps := [.invoke {invoke AttemptExamples.deny with tag := none}]}

def env := {CoverPayment.inputs with network := taira.bytes}

def start : PrincipalCheckpoint.Checkpoint 2 := ⟨prior,[PrincipalPayment.permit]⟩

variable (enc : Encoding) (base : Users) (inputs : PrincipalAudit.Inputs directory)

theorem refused : SerialRelease.release (policy enc base) prior [page] [] = some (prior,[]) := by
  have valid : prior.used.Nodup := by simp [prior,SerialExamples.used]
  have empty : PostedHistory.posted opening page.steps = [] := rfl
  have pass : SerialGate.inspect (policy enc base) opening page = some [] := by
    unfold SerialGate.inspect
    rw [AttemptGate.normalized]
    exact AttemptFixture.quiet enc base
  have commit : SerialGate.commit (policy enc base) prior page = some (prior,[]) :=
    SerialGate.noPayment valid empty pass
  exact SerialRelease.accepted.mpr ⟨⟨_,SerialRun.cons.mpr
    ⟨_,_,[],commit,SerialRun.empty.mpr ⟨valid,rfl,rfl⟩,rfl⟩⟩,pass⟩

variable (registry : Option ProfileGuard.Registry)

set_option maxHeartbeats 30000000 in
theorem emptyScan : FragmentGuard.check (CurlRelease.Projection.codecs CoverPayment.modelCodecs)
    CoverPayment.localCredentials [] = true := by decide +kernel

theorem unchanged :
    release ⟨policy enc base,some []⟩ env inputs start [page] [] = some (start,[]) := by
  apply PrincipalRelease.accepted.mpr
  refine ⟨refused enc base,⟨rfl,?_⟩,rfl⟩
  let a := PrincipalRelease.fields (policy enc base) [page]
  have ok : ProfileExposure.permits a [] [] = true := by
    change (true && (PrincipalPrivacy.inspect a [] && (PrincipalPrivacy.inspect a [] && true))) = true
    have h : PrincipalPrivacy.inspect a [] = true := emptyScan
    rw [h]
    rfl
  change ProfileExposure.audit a [] [] [[],[],[],[],[],[],[]] = true
  apply ProfileExposure.checked.mpr
  refine ⟨ok,?_⟩
  intro out mem
  have eq : out = [] := by simpa using mem
  subst out
  exact ⟨ok,ok⟩

theorem audited : PrincipalEvent.Audit ⟨policy enc base,some []⟩ env inputs start start [page] [] [] := by
  apply PrincipalEvent.checked (unchanged enc base inputs) rfl rfl rfl (fun _ => rfl)
  intro x mem
  obtain rfl := List.mem_singleton.mp (show x ∈ [(invoke AttemptExamples.deny).inv] from mem)
  exact PrincipalPayment.mapped _ List.mem_cons_self

theorem wrongNetwork :
    release ⟨policy enc base,registry⟩ CoverPayment.inputs inputs start [page] [] = none := by
  rw [release,show start.native = prior from rfl,refused]
  rfl

theorem duplicate :
    release ⟨policy enc base,registry⟩ env inputs {start with tickets := start.tickets ++ start.tickets}
      [page] [] = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  rintro ⟨finish,reply⟩ ok
  have paid := (PrincipalSettlement.accepted.mp (PrincipalRelease.accepted.mp ok).2.2).2.2.2
  have valid := (TicketLedger.ok.mp (PrincipalCheckpoint.accepted.mp paid).2).1
  have unique := (PrincipalLimits.valid_iff.mp valid).1
  simp [start] at unique

open Lean in
run_elab do
  for name in #[`PrincipalDenial.refused,
      `PrincipalDenial.emptyScan,
      `PrincipalDenial.unchanged,
      `PrincipalDenial.audited,
      `PrincipalDenial.wrongNetwork,
      `PrincipalDenial.duplicate] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end PrincipalDenial
