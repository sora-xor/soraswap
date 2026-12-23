/- SPDX-License-Identifier: Apache-2.0 -/
import C10WalletBalance
import SoraSwap.RosterExamples

namespace WalletExamples
open SoraSwap
open CredentialExamples (users payment send)
open SharedCheckExamples (pay opening)
open NativeOwnerRules (Encoding owner)
open NativeC10Consent (Users)
open PostedHistory (batch)
open WalletRegistry (ids)
open WalletHistory (posted)
open WriterChecks (row)
open SigningFiles (Bytes)
open SeedEcho.Projection (base64)
set_option Elab.async false

def rowOnly := {row with policy := {row.policy with idle := [2]}}

theorem roster :
    ids (MultiSigner.events payment) [1,1] [rowOnly] = [0,1,1,2] := by
  rfl

theorem duplicate (enc : Encoding) (guard : Users) :
    WalletRegistry.valid enc guard users (ids (MultiSigner.events payment) [1,1] [rowOnly]) =
      WalletRegistry.valid enc guard users [2,1,0] := by
  rw [roster]
  apply WalletRegistry.same
  simp [or_comm,or_assoc]

theorem registered (enc : Encoding) :
    WalletBalance.policy enc (fun _ => false) payment [] [rowOnly]
      (owner enc (users.verification 2)) = true := by
  exact WalletRegistry.enrolled.mpr (.inr ⟨2,.inr (.inr ⟨rowOnly,List.mem_cons_self,List.mem_cons_self⟩),rfl⟩)

theorem omitted (enc : Encoding) (forms : ResponseTokens.Codecs) (secrets : ClientEcho.Credentials) :
    WalletScreen.release enc (fun _ => false) opening payment forms secrets [] [] [] [rowOnly] [] =
      none := by
  exact WalletScreen.missing (i := 2) (.inr (.inr ⟨rowOnly,List.mem_cons_self,List.mem_cons_self⟩)) rfl

theorem aliases :
    posted users [batch (pay 0)] 1 = true ∧ posted users [batch (pay 0)] 2 = false ∧
    posted users [batch (pay 0),batch (pay 2)] 2 = true := by
  exact ⟨rfl,rfl,rfl⟩

theorem detached :
    SignerRoster.shared users [send,RosterExamples.detached 2] 2 = true ∧
    posted users [batch (pay 0)] 2 = false := by
  exact ⟨RosterExamples.later_signature.2,aliases.2.1⟩

/-- Every split of a longer binary message encoded as one Base64
string trips the writer's own check once the fragments are joined. -/
theorem split (before after : Bytes) (i : Nat) :
    let wire := base64 (before ++ (CoverPayment.users.secret 0).val ++ after)
    WalletScreen.test row.policy.forms row.policy.credentials [row]
      (wire.take i ++ wire.drop i) = false := by
  intro wire
  rw [List.take_append_drop]
  have accepted := WriterCredentials.screened WriterChecks.accepted row List.mem_cons_self
  have complete := PrivateCoverage.ready_iff.mp (Bool.and_eq_true_iff.mp accepted).1
  have active : CredentialBinding.Uses (MultiSigner.events row.run.xs) 0 :=
    .inl ⟨.browser CoverPayment.delivery,List.mem_cons_self⟩
  have whole : List.IsInfix wire wire := ⟨[],[],by simp⟩
  have fail := SeedIntervals.withheld complete (.inl active) whole .literal whole
    (SeedCompact.canonical _).1 ⟨before,after,by rfl⟩
  exact Bool.and_eq_false_iff.mpr (.inl fail)

open Lean in
run_elab do
  for name in #[`WalletExamples.roster,
      `WalletExamples.duplicate,
      `WalletExamples.registered,
      `WalletExamples.omitted,
      `WalletExamples.aliases,
      `WalletExamples.detached,
      `WalletExamples.split] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WalletExamples
