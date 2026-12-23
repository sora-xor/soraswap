/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CallPayload
import SoraSwap.ObjectSize
import SoraSwap.CallBinding
import SoraSwap.RequestDigests
import SoraSwap.Authority

/-! Rebuild a browser transaction from its approved fields and compare all nine encoded fields with both observed byte strings. No signing key is an input to the reconstruction. -/
namespace SoraSwap.PayloadBinding

open NoritoChecksum (Bytes)
open IdSyntax (Profile)
open AssetIntent (Ticket)
open AssetValues (Values)
open BrowserSubmission (Delivery)
open SignedCalls (Context)
open CallFrame (executable)
open CallPayload (Parts bare Fits)
open CallBinding (make)

variable {c : Context}

def quote (d : Delivery c) :=
  PayloadFee.build d.prep.stable.fee.gas (PayloadFee.rows d.prep.stable.fee)

def parts (d : Delivery c) (t : Ticket) (image : Bytes) (args : Option Bytes) (fee : Bytes) : Parts :=
  let call := make t image args
  ⟨d.sent.req.network,AccountHeader.identifier c.pk.val,d.prep.stable.created,
    executable call,d.prep.stable.ttl,fee,PayloadMetadata.build call t.args⟩

def rebuild (p : Profile) (chain : UInt16) (d : Delivery c) (t : Ticket) (image : Bytes) :
    Option Parts := do
  if image.length > CallBinding.maximum then none else
  if CallArtifact.literal image ≠ d.prep.stable.code.codeHash then none else
  let args ← MixedBinding.expected p chain t
  if CallFrame.Fits (make t image args) then
    let fee ← quote d
    let x := parts d t image args fee
    if Fits x then some x else none
  else none

def inspect (p : Profile) (chain : UInt16) (d : Delivery c) (t : Ticket) (image : Bytes) :=
  (rebuild p chain d t image).any fun x =>
    decide (bare x = d.exchange.localPayload ∧ bare x = d.exchange.draft.payload)

structure Linked (p : Profile) (chain : UInt16) (d : Delivery c) (t : Ticket) (vs : Values)
    (image : Bytes) (args : Option Bytes) (fee : Bytes) : Prop where
  approved : CallBinding.Accepted p chain d t vs image (executable (make t image args)) args
  payment : quote d = some fee
  fits : Fits (parts d t image args fee)
  localBytes : bare (parts d t image args fee) = d.exchange.localPayload
  submitted : bare (parts d t image args fee) = d.exchange.draft.payload

variable {p : Profile} {chain : UInt16} {d : Delivery c} {t : Ticket} {vs : Values}
  {image fee : Bytes} {args : Option Bytes} {sig : String}

theorem exact (cert : CallBinding.Certified chain d t vs) :
    inspect p chain d t image = true ↔ ∃ a f, Linked p chain d t vs image a f := by
  simp only [inspect,Option.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨x,yes,localBytes,submitted⟩
    rw [rebuild] at yes
    split at yes
    · cases yes
    rename_i size
    split at yes
    · cases yes
    rename_i hash
    obtain ⟨a,got,rest⟩ := Option.bind_eq_some_iff.mp yes
    split at rest
    · rename_i small
      obtain ⟨f,paid,h⟩ := Option.bind_eq_some_iff.mp rest
      dsimp only at h
      split at h
      · rename_i fits
        cases h
        exact ⟨a,f,⟨Nat.le_of_not_gt size,Decidable.of_not_not hash,(CallBinding.argument_iff cert).mp got,
          CallFrame.exact.mpr ⟨small,rfl⟩⟩,paid,fits,localBytes,submitted⟩
      · cases h
    · cases rest
  · rintro ⟨a,f,ok⟩
    have arg := (CallBinding.argument_iff cert).mpr ok.approved.arguments
    refine ⟨_,?_,ok.localBytes,ok.submitted⟩
    simp only [rebuild,Nat.not_lt.mpr ok.approved.size,ok.approved.approved,ne_eq,not_true_eq_false,
      arg,ok.approved.bytes.1,ok.payment,Option.bind_eq_bind,Option.bind_some,ok.fits,↓reduceIte]

structure Certificate (chain : UInt16) (d : Delivery c) (t : Ticket) (vs : Values) (sig : String) : Prop where
  target : CallBinding.Certified chain d t vs
  browser : BrowserSubmission.Bound d sig
  signed : RequestDigests.Verified d.sent sig
  authority : c.fields d.sent.req.body "authority" =
    some (Authority.Projection.authority chain c.pk)
  space : ∀ p, MixedRows.Allowed p chain vs → (ArgumentObject.bytes t.args).length ≤ 7035
  compare : ∀ p image, inspect p chain d t image = true ↔ ∃ a f, Linked p chain d t vs image a f

theorem establish (cert : CallBinding.Certified chain d t vs) (ok : BrowserSubmission.Bound d sig)
    (verified : RequestDigests.Verified d.sent sig)
    (authority : c.fields d.sent.req.body "authority" =
      some (Authority.Projection.authority chain (EdPublic.derive c.sk)))
    (space : ∀ p, MixedRows.Allowed p chain vs → (ArgumentObject.bytes t.args).length ≤ 7035) :
    Certificate chain d t vs sig := by
  rw [← verified.verified.confirmed.profile] at authority
  exact ⟨cert,ok,verified,authority,space,fun _ _ => exact cert⟩

end SoraSwap.PayloadBinding
