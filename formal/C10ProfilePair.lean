/- SPDX-License-Identifier: Apache-2.0 -/
import C10PrincipalPayment
import SoraSwap.ProfileSettlement

/-! Two profiles share the synthetic cover signer. Each supplies its
own Basic credentials. Only one successful call consumes a ticket. -/
namespace ProfilePair
open SoraSwap
open CoverPayment (delivery chain)
open PrincipalPayment (start finish selected profiles)
open WireCover (receipt)
open AttemptExamples (retry)
open SignedExample (network)
open ProfileGuard (Registry)
set_option Elab.async false
set_option maxRecDepth 65536

def active := ProfileHistory.name delivery.sent

-- Change only the requested and signer environment for the extra send.
def prep : BrowserSubmission.Preparation :=
  {CoverPayment.prep with raw := {CoverPayment.raw with
    scope := {CoverPayment.raw.scope with requestedEnv := "local", signerEnv := "local"}}}

def exchange : Protocol.Exchange (DetachedSigning.Projection.digest SignedExample.blake) :=
  {CoverPayment.exchange with
    draft := prep.draft
    reached := CoverPayment.reached
    native := CoverPayment.exchange.native}

def localInput : BrowserSubmission.Input BrowserExample.context :=
  {CoverPayment.input with prep, native := fun _ _ => ⟨exchange,rfl⟩}

theorem submitted : localInput.send = some (exchange,CoverPayment.wire) := by
  have destination : localInput.attempt.destination = some BrowserExample.endpoint :=
    CoverPayment.destination
  have recorded : BrowserSignatures.record localInput.attempt = some exchange := by
    unfold BrowserSignatures.record
    split
    · rename_i missing
      rw [destination] at missing
      exact nomatch missing
    · rfl
  exact (BrowserSubmission.Input.send_iff ..).mpr
    ⟨recorded,((BrowserSubmission.Input.send_iff ..).mp CoverPayment.submitted).2⟩

def other : BrowserSubmission.Delivery BrowserExample.context :=
  ⟨localInput,exchange,CoverPayment.wire,submitted,delivery.decoded⟩

def history : List (MultiSigner.Step CoverPayment.users 2) :=
  .observe (.send 1 (.browser other)) :: retry

def first := ("test","testnet-fixture")
def second := ("local","local-fixture")
def roster : Registry :=
  [(active,⟨some delivery.sent.call.secret,some first⟩),
   ("local",⟨some delivery.sent.call.secret,some second⟩)]

def clients (login : ProfileGuard.Login) : PrincipalAudit.Inputs CoverPayment.users :=
  fun i =>
    let pair := if i = 0 then first else login
    {profiles i with destination := fun s =>
      {(profiles i).destination s with basic := some (ClientEcho.utf8 (ProfileProxy.joined pair))}}

def settle (login : ProfileGuard.Login) :=
  ProfileSettlement.advance chain network CoverPayment.inputs (clients login) selected roster
    start history [receipt]

theorem booked : PrincipalCheckpoint.advance chain network start history [receipt] = some finish :=
  PrincipalPayment.approved

-- Execute the privacy and source checks. The kernel checks the native
-- checkpoint and replay independently of these two interpreter results.
#guard (settle second).isSome
#guard (settle first).isNone

theorem different : active = "testnet" ∧ ProfileHistory.name other.sent = "local" ∧
    delivery.sent.req = other.sent.req ∧
    ClientEcho.utf8 (ProfileProxy.joined first) ≠ ClientEcho.utf8 (ProfileProxy.joined second) :=
  ⟨rfl,rfl,rfl,by decide +kernel⟩

-- Prove the positive login decisions independently of the executable
-- scan. Both browser sends occur in the history checked by booked.
theorem identified :
    ProfileLogin.ready roster = true ∧
    CoverPayment.sent ∈ MultiSigner.events history ∧
    SignerTimeline.Event.send (p := CoverPayment.users) 1 (.browser other) ∈ MultiSigner.events history ∧
    SettlementPrivacy.UniqueLogin roster (clients second) 0 delivery ∧
    SettlementPrivacy.UniqueLogin roster (clients second) 1 other := by
  have one : (some first).all ProfileLogin.valid = true := by decide +kernel
  have two : (some second).all ProfileLogin.valid = true := by decide +kernel
  refine ⟨by decide +kernel,List.mem_cons_of_mem _ List.mem_cons_self,List.mem_cons_self,
    ⟨⟨some delivery.sent.call.secret,some first⟩,rfl,rfl,rfl,?_⟩,
    ⟨⟨some delivery.sent.call.secret,some second⟩,rfl,rfl,rfl,?_⟩⟩
  · intro candidate ok h
    exact h.elim (ProfileLogin.bytes_injective one ok)
      (ProfileLogin.header_injective (c := (clients second 0).codecs) one ok)
  · intro candidate ok h
    exact h.elim (ProfileLogin.bytes_injective two ok)
      (ProfileLogin.header_injective (c := (clients second 1).codecs) two ok)

-- A valid replacement must be exactly the local login or the whole
-- settlement fails, regardless of whether its key is shared.
theorem substituted (login : ProfileGuard.Login) (valid : ProfileLogin.valid login = true)
    (changed : login ≠ second) : settle login = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro last pass
  have ok := (PrincipalSettlement.accepted.mp (ProfileSettlement.accepted.mp pass).1).2.1
  have hit : SignerTimeline.Event.send (p := CoverPayment.users) 1 (.browser other) ∈
      MultiSigner.events history := List.mem_cons_self
  have mismatch : ((clients login 1).destination other.sent).basic ≠
      (ProfileGuard.resolve roster (ProfileHistory.name other.sent)).basic.map
        (fun pair => ClientEcho.utf8 (ProfileProxy.joined pair)) := by
    have two : ProfileLogin.valid second = true := by decide +kernel
    exact fun h => changed (Option.some.inj (ProfileLogin.bytes_injective
      (a := some login) (b := some second) valid two h))
  have denied := SettlementPrivacy.mismatch (a := selected) (ins := clients login) hit mismatch
  exact Bool.false_ne_true (denied.symm.trans ok)

theorem wrongProfile : settle first = none :=
  substituted first (by decide +kernel) (by decide +kernel)

theorem paid (ok : (settle second).isSome = true) :
    ProfileSettlement.Result chain network CoverPayment.inputs (clients second) selected roster
      start finish history [receipt] := by
  obtain ⟨last,pass⟩ := Option.isSome_iff_exists.mp ok
  have state := (PrincipalSettlement.accepted.mp (ProfileSettlement.accepted.mp pass).1).2.2.2
  have same : last = finish := Option.some.inj (state.symm.trans booked)
  subst last
  exact ProfileSettlement.sound checked PrincipalPayment.predictions (fun _ => rfl) PrincipalPayment.mapped pass

theorem replay :
    PrincipalReplay.replay CoverPayment.inputs CoverPayment.users.verification
      start.native.balances start.tickets (SourceReplay.requests start.native.balances history) =
        some (finish.native.balances,finish.tickets) := by
  change PrincipalReplay.replay _ _ _ _ (SourceReplay.requests CoverPayment.opening retry) = _
  rw [SourceReplay.requests,AttemptExamples.denied.2.orders,AttemptExamples.admitted.1]
  exact PrincipalPayment.replay

theorem fixed (a : PrincipalPrivacy.Selection) :
    PrincipalSettlement.advance chain network CoverPayment.inputs (clients second)
      (SettlementPrivacy.fixed a) start history [receipt] = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro last pass
  have screen := (PrincipalSettlement.accepted.mp pass).2.1
  have ok := (PrincipalPrivacy.accepted.mp (SettlementPrivacy.fixed_exact ▸ screen)).2
  have x := ok CoverPayment.sent (List.mem_cons_of_mem _ List.mem_cons_self)
    (ClientEcho.utf8 (ProfileProxy.joined first)) rfl
  have y := ok (.send 1 (.browser other)) List.mem_cons_self
    (ClientEcho.utf8 (ProfileProxy.joined second)) rfl
  simp only [PrincipalPrivacy.configured,Option.any_eq_true,Prod.exists,decide_eq_true_eq] at x y
  obtain ⟨_,_,left,e⟩ := x
  obtain ⟨_,_,right,f⟩ := y
  cases Option.some.inj (left.symm.trans right)
  exact different.2.2.2 (e.trans f.symm)

open Lean in
run_elab do
  for name in #[`ProfilePair.submitted,
      `ProfilePair.booked,
      `ProfilePair.different,
      `ProfilePair.identified,
      `ProfilePair.substituted,
      `ProfilePair.wrongProfile,
      `ProfilePair.paid,
      `ProfilePair.replay,
      `ProfilePair.fixed] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end ProfilePair
