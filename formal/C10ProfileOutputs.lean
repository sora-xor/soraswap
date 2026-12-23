/- SPDX-License-Identifier: Apache-2.0 -/
import C10SerialSecurity
import SoraSwap.ProfileExposure

/-! Check the browser and native captures in the same order as the
serial release. Also check each separately observable stream and the
public HTTP inputs followed by each of those streams. -/
namespace ProfileOutputs
open SoraSwap
open SignerTimeline (Population)
open MultiSigner (events)
open SerialRun (steps receipts)
open SerialGate (Entry)
open PrincipalAudit (Inputs)
open PrincipalPrivacy (Selection)
open SigningFiles (Bytes)
open ProfileExposure (requests sequences ProtectedBlock)
open ProfileGuard (Registry)
open CodeC10Privacy (Channel)
set_option Elab.async false

variable {n : Nat} {p : Population} {pages : List (Entry p n)}
  {order : List (Option Channel)} {raw block : Bytes} {a : Selection}
  {r : Registry} {ins : Inputs p}

def streams (pages : List (Entry p n)) (order : List (Option Channel)) (raw : Bytes) :=
  let packets := pages.flatMap Entry.packets
  WirePrivacy.joined (WireTrace.browser (events (steps pages))) raw packets order ::
  WirePrivacy.joined (receipts pages) raw packets order ::
  WriterCredentials.outputs raw packets order

def check (policy : SettlementPrivacy.Policy) (ins : Inputs p)
    (pages : List (Entry p n)) (order : List (Option Channel)) (raw : Bytes) :=
  match policy.registry with
  | none => true
  | some registry =>
    ProfileExposure.audit policy.toSelection registry (requests ins (events (steps pages)))
      (streams pages order raw)

def Protected (a : Selection) (r : Registry) (ins : Inputs p)
    (pages : List (Entry p n)) (order : List (Option Channel)) (raw : Bytes) :=
  ∀ b ∈ sequences (requests ins (events (steps pages))) (streams pages order raw),
    ProtectedBlock a r (events (steps pages)) b

theorem protectedStreams (auth : SettlementPrivacy.accept (SettlementPrivacy.server a r)
    ins (events (steps pages)) = true)
    (ok : check (SettlementPrivacy.server a r) ins pages order raw = true) :
    Protected a r ins pages order raw :=
  fun _ mem => ProfileExposure.protectedAll (SettlementPrivacy.server_exact.mp auth).1
    (req := requests ins (events (steps pages))) (outs := streams pages order raw) ok mem

theorem individual (ok : Protected a r ins pages order raw) (mem : block ∈ streams pages order raw) :
    ProtectedBlock a r (events (steps pages)) block ∧
    ProtectedBlock a r (events (steps pages)) (requests ins (events (steps pages)) ++ block) :=
  ⟨ok _ (ProfileExposure.sequence_iff.mpr (.inr (.inl mem))),
    ok _ (ProfileExposure.sequence_iff.mpr (.inr (.inr ⟨block,mem,rfl⟩)))⟩

theorem captures (ok : Protected a r ins pages order raw) :
    let packets := pages.flatMap Entry.packets
    let safe := ProtectedBlock a r (events (steps pages))
    safe (WirePrivacy.joined (WireTrace.browser (events (steps pages))) raw packets order) ∧
    safe (WirePrivacy.joined (receipts pages) raw packets order) ∧
    ∀ b ∈ WriterCredentials.outputs raw packets order, safe b := by
  exact ⟨(individual ok List.mem_cons_self).1,
    (individual ok (List.mem_cons_of_mem _ List.mem_cons_self)).1,
    fun _ m => (individual ok (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))).1⟩

theorem reply (ok : Protected a r ins pages order raw) :
    ProtectedBlock a r (events (steps pages)) raw ∧
    ProtectedBlock a r (events (steps pages)) (requests ins (events (steps pages)) ++ raw) :=
  individual ok (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem refused {name : String} {binding : SignerAccess.Binding} {user pass : String}
    (profile : (name,binding) ∈ r) (auth : binding.basic = some (user,pass))
    (nonempty : pass ≠ "")
    (seen : block ∈ sequences (requests ins (events (steps pages))) (streams pages order raw))
    (leak : List.IsInfix (ClientEcho.utf8 pass) block) :
    check (SettlementPrivacy.server a r) ins pages order raw = false :=
  ProfileExposure.reject (a := a) profile auth nonempty seen leak

open Lean in
run_elab do
  for name in #[`ProfileOutputs.protectedStreams,
      `ProfileOutputs.individual,
      `ProfileOutputs.captures,
      `ProfileOutputs.reply,
      `ProfileOutputs.refused] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end ProfileOutputs
