/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.IntentHandoff
import SoraSwap.TransactionSize
import SoraSwap.QuoteTerms

/-! Exact domain of the local reconstruction for a 60-byte contract
address. The user need not supply a size or compact-prefix assumption. -/
namespace SoraSwap.PayloadCapacity

open NoritoChecksum (Bytes)
open SignedCalls (Context)
open BrowserSubmission (Delivery)
open AssetIntent (Ticket)
open AssetValues (Values)
open IdSyntax (Profile)
open PayloadBinding (rebuild quote parts Certificate)
open CallPayload (Parts bare Fits)
open CallBinding (make)

variable {c : Context} {profile : Profile} {chain : UInt16} {d : Delivery c}
  {t : Ticket} {vs : Values} {sig : String} {image fee : Bytes} {a : Option Bytes} {x : Parts}

structure Accepted (profile : Profile) (chain : UInt16) (d : Delivery c)
    (vs : Values) (image : Bytes) : Prop where
  file : image.length ≤ CallBinding.maximum
  code : CallArtifact.literal image = d.prep.stable.code.codeHash
  admitted : MixedRows.Allowed profile chain vs
  terms : QuoteTerms.Valid d
  marker : (d.sent.req.network.getLast?.getD 0).toNat % 2 = 1
  created : d.prep.stable.created < 256^8

theorem space (cert : Certificate chain d t vs sig) (address : (ClientEcho.utf8 t.address).length = 60)
    (input : MixedBinding.expected profile chain t = some a)
    (payment : quote d = some fee) (image : Bytes) :
    CallFrame.Fits (make t image a) ∧
    (bare (parts d t image a fee)).length ≤ 13660 := by
  have allowed := (cert.target.mixed.complete profile).mp ⟨a,decide_eq_true input⟩
  have target : TransactionSize.Target (make t image a) :=
    ⟨address,cert.target.length,CallArtifact.size image,
      CallBinding.bounded ((CallBinding.argument_iff cert.target).mp input)⟩
  obtain ⟨call,method⟩ := TransactionSize.executable_size target
  have metadata := TransactionSize.metadata target (cert.space _ allowed)
  exact ⟨call,TransactionSize.transaction _ d.sent.net.size (AccountHeader.id_size _)
    method (QuoteTerms.recovered payment).2 metadata⟩

theorem built (cert : Certificate chain d t vs sig) (address : (ClientEcho.utf8 t.address).length = 60)
    (ok : Accepted profile chain d vs image) :
    ∃ a f, MixedBinding.expected profile chain t = some a ∧ quote d = some f ∧
      rebuild profile chain d t image = some (parts d t image a f) ∧
      (bare (parts d t image a f)).length ≤ 13660 := by
  obtain ⟨args,matched⟩ := (cert.target.mixed.complete profile).mpr ok.admitted
  have input : MixedBinding.expected profile chain t = some args := of_decide_eq_true matched
  obtain ⟨f,payment⟩ := QuoteTerms.exact.mpr ok.terms
  obtain ⟨call,room⟩ := space cert address input payment image
  obtain ⟨_,created,pos,ttl,_⟩ := cert.browser.budget
  have time : 0 < d.prep.stable.ttl ∧ d.prep.stable.ttl < 256^8 := by
    rw [ttl]
    decide
  have fits : Fits (parts d t image args f) :=
    ⟨d.sent.net.size,ok.marker,AccountHeader.id_size _,(show 0 < d.prep.stable.created by rw [created]; exact pos),ok.created,
      time.1,time.2,Nat.lt_of_le_of_lt room (by decide)⟩
  refine ⟨args,f,input,payment,?_,room⟩
  simp only [rebuild,Nat.not_lt.mpr ok.file,ok.code,ne_eq,not_true_eq_false,input,call,payment,
    Option.bind_eq_bind,Option.bind_some,fits,↓reduceIte]

theorem required (cert : Certificate chain d t vs sig)
    (yes : rebuild profile chain d t image = some x) :
    Accepted profile chain d vs image ∧
      ∃ a f, MixedBinding.expected profile chain t = some a ∧ quote d = some f ∧
        parts d t image a f = x := by
  rw [rebuild] at yes
  split at yes
  · cases yes
  rename_i size
  split at yes
  · cases yes
  rename_i code
  obtain ⟨args,got,rest⟩ := Option.bind_eq_some_iff.mp yes
  split at rest
  · obtain ⟨f,payment,h⟩ := Option.bind_eq_some_iff.mp rest
    dsimp only at h
    split at h
    · rename_i fits
      cases h
      have allowed := (cert.target.mixed.complete profile).mp ⟨_,decide_eq_true got⟩
      exact ⟨⟨Nat.le_of_not_gt size,Decidable.of_not_not code,allowed,QuoteTerms.exact.mp ⟨_,payment⟩,
        fits.2.1,fits.2.2.2.2.1⟩,args,f,got,payment,rfl⟩
    · cases h
  · cases rest

theorem exact (cert : Certificate chain d t vs sig) (address : (ClientEcho.utf8 t.address).length = 60) :
    (∃ x, rebuild profile chain d t image = some x) ↔ Accepted profile chain d vs image := by
  constructor
  · rintro ⟨_,yes⟩
    exact (required cert yes).1
  · intro ok
    obtain ⟨_,_,_,_,yes,_⟩ := built cert address ok
    exact ⟨_,yes⟩

theorem bounded (cert : Certificate chain d t vs sig) (address : (ClientEcho.utf8 t.address).length = 60)
    (yes : rebuild profile chain d t image = some x) :
    (bare x).length ≤ 13660 := by
  obtain ⟨_,_,_,a,f,rfl⟩ := required cert yes
  exact (space cert address a f image).2

theorem receipt (cert : Certificate chain d t vs sig) (address : (ClientEcho.utf8 t.address).length = 60)
    (ok : Accepted profile chain d vs image)
    (native : ∀ x, rebuild profile chain d t image = some x → bare x = d.exchange.localPayload) :
    d.exchange.draft.payload.length ≤ 13660 ∧
      ∃ a f, PayloadReceipt.Signed profile chain d t vs sig image a f := by
  obtain ⟨x,yes⟩ := (exact cert address).mpr ok
  have same := native x yes
  exact ⟨by rw [← d.exchange.payload_eq,← same]; exact bounded cert address yes,
    (PayloadReceipt.exact cert).mp (IntentHandoff.local_iff.mpr ⟨_,yes,same⟩)⟩

end SoraSwap.PayloadCapacity
