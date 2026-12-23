/- SPDX-License-Identifier: Apache-2.0 -/
import C10CarrierDisclosure
import C10CarrierExamples
import C10SerialFixture

/-! The prior synthetic payment remains recorded across two omitted
invocations. Advancing a block with no tracked postings still ages a draft. -/
namespace CarrierFixture
open SoraSwap
open SerialFixture (first second prior policy)
open WalletAdmission (directory)
open NativeOwnerRules (Encoding)
open NativeC10Consent (Users)
open CarrierGate (Proposal Head check)
open CarrierRace (install)
open AttemptFixture (refused)
open WireCover (receipt)
open CarrierIdentity (key)
set_option Elab.async false

def reserved := CarrierIndex.record CarrierIndex.empty [key receipt]
def start : Head 2 := ⟨prior,reserved⟩
def next : Head 2 := ⟨prior,CarrierIndex.record reserved []⟩
def candidate : Proposal directory 2 := ⟨1,[],[first,second],[none,none],[]⟩

variable (enc : Encoding) (base : Users)

theorem accepted : check (policy enc base) start candidate = some (next,[]) := by
  apply CarrierGate.accepted.mpr
  refine ⟨?_,?_,rfl,SerialFixture.accepted enc base⟩
  · apply CarrierIndex.accepted.mpr
    exact ⟨rfl,CarrierIndex.valid.mpr ⟨by simp [candidate,CarrierSources.ids],List.nodup_nil⟩,rfl⟩
  · rfl

theorem race (rival : Proposal directory 2) :
    install (policy enc base) start start candidate .after = (next,none) ∧
    install (policy enc base) start next rival .finish = (next,none) ∧
    install (policy enc base) start start candidate .finish = (next,some []) := by
  have ok := accepted enc base
  exact ⟨CarrierRace.lost ok,CarrierRace.stale (by change 1 ≠ 2; decide),
    CarrierRace.delivered ok⟩

private theorem held (k : SigningFiles.Bytes) :
    (CarrierIndex.record (CarrierIndex.record CarrierIndex.empty [k]) []).lookup k = some 1 := by
  simp [CarrierIndex.record,CarrierIndex.empty]

theorem replay (job : Proposal directory 2)
    (hit : key receipt ∈ CarrierSources.ids job.sources) :
    check (policy enc base) next job = none := by
  exact CarrierGate.replay (start := next) (h := 1) (held _) (by change 1 ≤ 2; decide) hit

private theorem denied {cfg : SerialGate.Policy} {s : Head 2} {j : Proposal directory 2}
    (bad : SerialRelease.release cfg s.book j.pages j.order = none) :
    install cfg s s j .finish = (s,none) := by
  apply CarrierRace.failed
  apply Option.eq_none_iff_forall_not_mem.mpr
  rintro ⟨fin,reply⟩ pass
  have blocked := CarrierGate.serial pass
  rw [bad] at blocked
  contradiction

theorem exposed (i : Nat) :
    install (policy enc base) start start {candidate with pages :=
      [first,{second with steps := refused ++ [.observe (.exposeKey i)]}]} .finish =
      (start,none) := by
  exact denied (SerialFixture.exposed enc base i)

open Lean in
run_elab do
  for name in #[`CarrierFixture.accepted,
      `CarrierFixture.race,
      `CarrierFixture.replay,
      `CarrierFixture.exposed] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end CarrierFixture
