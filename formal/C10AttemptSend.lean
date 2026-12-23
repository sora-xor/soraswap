/- SPDX-License-Identifier: Apache-2.0 -/
import C10AttemptFixture
import C10AttemptScreen

/-! A denied invocation after a synthetic browser send. The fixture
deliberately chooses the public entrypoint as a test password. -/
namespace AttemptSend
open SoraSwap
open MultiSigner (Step events ledger)
open CoverPayment (users sent opening invoke modelCodecs method)
open AttemptExamples (deny)
open AttemptFixture (clear client)
open WireCover (receipt)
open WireTrace (browser)
open AttemptRollback (trim)
open PostedHistory (posted)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open ClientEcho (Credentials utf8)
set_option Elab.async false

def failed : List (Step users 2) := [.observe sent,.invoke (invoke deny)]

def credentials : Credentials :=
  {CoverPayment.localCredentials with login := some ("test",method)}

theorem retained :
    trim opening failed = [.observe sent] ∧
    events failed = [sent] ∧ browser (events failed) = [receipt] := by
  exact ⟨rfl,rfl,rfl⟩

theorem unpaid :
    Ledger.run deny opening (invoke deny).inv.ops = none ∧
    ledger opening failed = opening ∧ posted opening failed = [] ∧
    EarlierSend.check opening failed [] = true ∧
    WireList.verify 369 WireNetwork.taira (WireList.project users) (posted opening failed) [] = true := by
  have same := AttemptRollback.preserved opening failed
  rw [retained.1] at same
  rw [same.balances,same.orders,EarlierSend.congruent same]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem ready : PrivateCoverage.ready modelCodecs credentials (events failed) [] [] = true := by
  have covered : PrivateCoverage.includes modelCodecs credentials SignedExample.sk = true :=
    PrivateCoverage.includes_iff.mpr
      ⟨SigningKeys.encode .secret true SignedExample.sk,.key rfl (by decide),
        SigningKeys.parse_encode .secret true SignedExample.sk⟩
  rw [retained.2.1]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨covered,rfl⟩,rfl⟩,rfl⟩

theorem collision :
    receipt ∈ browser (events failed) ∧ utf8 method ∈ WirePrivacy.fields receipt ∧
    credentials.login = some ("test",method) ∧ method ≠ "" := by
  rw [retained.2.2]
  refine ⟨List.mem_cons_self,?_,rfl,by decide⟩
  exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

theorem blocked :
    WirePrivacy.audit (events failed) modelCodecs credentials [] [] []
      (browser (events failed)) [] [] [] = false := by
  obtain ⟨mem,field,login,nonempty⟩ := collision
  apply Bool.eq_false_iff.mpr
  intro pass
  have self : List.IsInfix (utf8 method) (utf8 method) := ⟨[],[],by simp⟩
  exact (AttemptScreen.checked pass).1.privacy.forms _ (WirePrivacy.inside mem field)
    _ _ .literal self method ⟨nonempty,method,.password login,.inl rfl⟩ self

theorem withheld (enc : Encoding) (protect : Users) :
    AttemptGate.release clear client enc protect opening failed modelCodecs credentials
      [] [] [] [] [] [] = none := by
  obtain ⟨mem,field,login,nonempty⟩ := collision
  exact AttemptScreen.password mem field login nonempty

open Lean in
run_elab do
  for name in #[`AttemptSend.retained,
      `AttemptSend.unpaid,
      `AttemptSend.ready,
      `AttemptSend.collision,
      `AttemptSend.blocked,
      `AttemptSend.withheld] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end AttemptSend
