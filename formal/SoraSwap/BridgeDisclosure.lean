/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeIsolation
import SoraSwap.SettlementPrivacy

/-! Offline check of the selected bridge delivery. In addition to the
per-request policy, screen the ordered request bodies with the actual
guest return bytes inserted immediately after the selected body. Never
include private Basic input or the internal register trace in this stream. -/
namespace SoraSwap.BridgeDisclosure
open SignerTimeline (Population Event)
open PrincipalAudit (Inputs)
open SettlementPrivacy (Policy)
open PrincipalPrivacy (Protected Hidden)
open BrowserSubmission (Delivery)
open CodeC10Region (Store)
open Privacy (Bytes)

variable {pop : Population} {k : Nat} {policy : Policy} {ins : Inputs pop}
  {before after : List (Event pop)} {d : Delivery (pop.context k)} {out : Store}

def bytes (out : Store) : Bytes :=
  (List.range (out.range.stop - out.range.start)).map fun i => ⟨out.byteAt i⟩

def body : Event pop → Bytes
  | .send _ e => match e.project with
    | .call s => s.wire.body
    | .other _ => []
  | _ => []

def events (before : List (Event pop)) (k : Nat) (d : Delivery (pop.context k))
    (after : List (Event pop)) := before ++ .send k (.browser d) :: after

def stream (before : List (Event pop)) (k : Nat) (d : Delivery (pop.context k)) (out : Store)
    (after : List (Event pop)) :=
  before.flatMap body ++ d.sent.wire.body ++ bytes out ++ after.flatMap body

def check (policy : Policy) (ins : Inputs pop) (before : List (Event pop)) (k : Nat)
    (d : Delivery (pop.context k)) (out : Store) (after : List (Event pop)) :=
  SettlementPrivacy.accept policy ins (events before k d after) &&
    PrincipalPrivacy.inspect policy.toSelection (stream before k d out after)

structure ProtectedDelivery (policy : Policy) (ins : Inputs pop) (before : List (Event pop))
    (k : Nat) (d : Delivery (pop.context k)) (out : Store) (after : List (Event pop)) : Prop where
  attested : ∃ sig, BrowserSubmission.Bound d sig ∧ CredentialBinding.Confirmed policy.derive d.sent sig
  timeline : CredentialGuard.Secure CredentialGuard.allUsers (events before k d after)
  joined : Protected policy.toSelection (events before k d after) (stream before k d out after)
  visible : ∀ raw ∈ PrincipalPrivacy.visible (ins k) d.sent,
    Protected policy.toSelection (events before k d after) raw
  basic : ∀ raw, ((ins k).destination d.sent).basic = some raw →
    ∀ part, List.IsInfix part raw → ∀ view, CurlRelease.Reading part view →
      ∀ i, CredentialBinding.Uses (events before k d after) i ∨ i ∈ policy.idle →
        Hidden (pop.secret i) view

theorem checked (ok : check policy ins before k d out after = true) :
    ProtectedDelivery policy ins before k d out after := by
  obtain ⟨auth,joined⟩ := Bool.and_eq_true_iff.mp ok
  have keys := SettlementPrivacy.credentials auth
  have seen : Event.send k (.browser d) ∈ events before k d after :=
    List.mem_append_right _ List.mem_cons_self
  obtain ⟨sig,bound⟩ := BrowserSubmission.submitted d
  exact ⟨⟨sig,bound,CredentialBinding.browser keys seen bound⟩,
    (CredentialBinding.accept_iff.mp keys).1,
    PrincipalPrivacy.inspected (SettlementPrivacy.screened auth) joined,
    fun _ mem => SettlementPrivacy.publicData auth seen mem,
    fun _ field => SettlementPrivacy.privateKeys auth seen field⟩

/-- A reader can begin partway through the request and stop partway
through the result. Detect leaks even if the two fragments pass alone. -/
theorem across {left right view : Bytes}
    (secure : ProtectedDelivery policy ins before k d out after)
    (suffix : List.IsSuffix left d.sent.wire.body) (prefixPart : List.IsPrefix right (bytes out))
    (read : CurlRelease.Reading (left ++ right) view) :
    Hidden (pop.secret k) view ∧
    ∀ t ∈ policy.confidential, ∀ word, word ≠ "" → PrincipalPrivacy.Form policy.toSelection t word →
      ¬ List.IsInfix (ClientEcho.utf8 word) view := by
  obtain ⟨a,tail⟩ := suffix
  obtain ⟨b,head⟩ := prefixPart
  have mem : List.IsInfix (left ++ right) (stream before k d out after) := by
    refine ⟨before.flatMap body ++ a,b ++ after.flatMap body,?_⟩
    simp only [stream,← tail,← head,List.append_assoc]
  have safe := secure.joined _ mem _ read
  exact ⟨safe.1 k (.inl (.inl ⟨_,List.mem_append_right _ List.mem_cons_self⟩)),safe.2⟩

end SoraSwap.BridgeDisclosure
