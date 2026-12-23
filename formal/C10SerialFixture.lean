/- SPDX-License-Identifier: Apache-2.0 -/
import C10SerialRecovery
import C10SerialSecurity
import C10SerialRetry

/-! A complete release with two denied attempts and one previously
reserved transaction. The prior record survives both denials. -/
namespace SerialFixture
open SoraSwap
open SerialGate (Policy Entry commit inspect)
open SerialRelease (release)
open AttemptFixture (refused)
open CoverPayment (opening modelCodecs localCredentials shown)
open WalletAdmission (directory inactive)
open NativeOwnerRules (Encoding)
open NativeC10Consent (Users)
open TransactionJournal (Checkpoint)
open SerialExamples (used)
set_option Elab.async false

def policy (enc : Encoding) (base : Users) : Policy :=
  ⟨AttemptFixture.clear,AttemptFixture.client,enc,
    WalletBalance.policy enc base inactive [1,2] [],modelCodecs,localCredentials⟩

def prior : Checkpoint 2 := ⟨opening,used⟩

def first : Entry directory 2 := ⟨refused,[1,2],[],[],[],[],[]⟩
def second : Entry directory 2 := ⟨refused,[],[],[],[],[],[]⟩

variable (enc : Encoding) (base : Users)

private theorem idleGate {n : Nat} {p : SignerTimeline.Population}
    {enc : Encoding} {guard : Users} {s : Ledger.State n} {forms : ResponseTokens.Codecs}
    {secrets : ClientEcho.Credentials} {idle : List Nat}
    (old : WalletScreen.release enc guard s ([] : List (MultiSigner.Step p n)) forms secrets idle [] [] [] [] =
      some []) :
    AttemptGate.release AttemptFixture.clear AttemptFixture.client enc guard
      s ([] : List (MultiSigner.Step p n)) forms secrets idle [] [] [] [] [] = some [] := by
  have screens := (WalletScreen.accepted.mp old).2.2 [] List.mem_cons_self
  have guarded := (WriterCredentials.accepted.mp (WalletScreen.accepted.mp old).1).2.2 [] List.mem_cons_self
  have audit : WirePrivacy.audit ([] : List (SignerTimeline.Event p)) forms secrets idle [] [] [] [] [] [] =
      true := by
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨guarded.1,rfl⟩,
      Bool.and_eq_true_iff.mpr ⟨screens.1,rfl⟩⟩
  exact AttemptGate.accepted.mpr ⟨WireTaira.accepted.mpr
    ⟨old,AttemptFixture.canonical,rfl,rfl,audit,audit⟩,rfl,rfl⟩

private theorem noEnrollment {p : SignerTimeline.Population}
    {enc : Encoding} {guard : Users} {forms : ResponseTokens.Codecs}
    {secrets : ClientEcho.Credentials}
    (clean : CodeC10Prefixes.read forms secrets CodeC10Scan.start [(true,[])] = true) :
    WalletScreen.release enc guard opening ([] : List (MultiSigner.Step p 2)) forms secrets [] [] [] [] [] =
      some [] := by
  exact WalletAdmission.empty rfl clean rfl

theorem noIdle : inspect (policy enc base) opening second = some [] := by
  have prev : WalletScreen.release enc (policy enc base).protect opening inactive
      modelCodecs localCredentials [] [] [] [] [] = some [] := by
    have tested := Bool.and_eq_true_iff.mp CoverPayment.checkedBytes
    refine noEnrollment ?_
    have last := List.all_eq_true.mp tested.2 shown.length (List.mem_range.mpr (by omega))
    rw [List.drop_length] at last
    exact last
  have silent : AttemptRollback.trim opening second.steps = inactive :=
    AttemptNoPayment.onlyEvents (AttemptFixture.denied enc base).2.1
  rw [inspect,AttemptGate.normalized,silent]
  exact idleGate prev

theorem serial : SerialRun.run (policy enc base) prior [first,second] = some (prior,[[],[]]) := by
  have valid : prior.used.Nodup := by simp [prior,used]
  have none := (AttemptFixture.denied enc base).2.1
  have a : commit (policy enc base) prior first = some (prior,[]) :=
    SerialGate.noPayment valid none (AttemptFixture.denied enc base).2.2.1
  have b : commit (policy enc base) prior second = some (prior,[]) :=
    SerialGate.noPayment valid none (noIdle enc base)
  exact SerialRun.cons.mpr ⟨_,_,_,a,SerialRun.cons.mpr
    ⟨_,_,[],b,SerialRun.empty.mpr ⟨valid,rfl,rfl⟩,rfl⟩,rfl⟩

theorem accepted : release (policy enc base) prior [first,second] [] = some (prior,[]) := by
  refine SerialRelease.accepted.mpr ⟨⟨_,serial enc base⟩,?_⟩
  unfold inspect
  rw [AttemptGate.normalized]
  exact AttemptFixture.quiet enc base

theorem exposed (i : Nat) :
    release (policy enc base) prior [first,{second with steps :=
      refused ++ [.observe (.exposeKey i)]}] [] = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  rintro ⟨fin,out⟩ pass
  have merged := (SerialRelease.accepted.mp pass).2
  unfold inspect at merged
  rw [AttemptGate.exposed (.inl ⟨i,by exact List.mem_cons_self⟩)] at merged
  exact Option.some_ne_none _ merged.symm

open Lean in
run_elab do
  for name in #[`SerialFixture.noIdle,
      `SerialFixture.serial,
      `SerialFixture.accepted,
      `SerialFixture.exposed] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end SerialFixture
