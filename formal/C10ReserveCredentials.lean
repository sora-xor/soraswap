/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverState

/-!
Protect the specific signer of a released receipt over each interval
and supported reading. File and export guarantees require the modeled
writer, source and publication checks for that same request.
-/
namespace ReserveCredentials
open SoraSwap
open CodeC10Exposure (Run)
open CodeC10HostFrame (Word)
open NativeC10ReceiptOutput (Released Plan)
open NativeC10ChildReceipt (Pair)
open NativeC10Privacy (View)
open AssetIntent (Ticket)
open SigningFiles (Bytes)
open ClientEcho (utf8)
open MultiSigner (events)
open CurlRelease (Reading)
open SignerTimeline (Event)

variable {n : Nat} {f : IdSyntax.Profile} {d : UInt16} {pair : Pair} {r : Run n Word}
  {tr : View n} {plan : Plan n} {tag : Ticket} {raw bs view part : Bytes}

theorem eventsClosed (shown : Released f d pair r tr plan tag raw) :
    ∀ i, Event.exposeKey i ∉ events r.xs ∧ Event.exposePassword i ∉ events r.xs := by
  obtain ⟨_,_,_,_,_,_,safe⟩ := shown.stream
  exact safe.credentials.1

theorem active (shown : Released f d pair r tr plan tag raw)
    (cut : List.IsInfix bs raw) (seen : Reading bs view) (frag : List.IsInfix part view) :
    let key := r.p.secret tag.key
    PrivateCoverage.Protected key bs ∧
    (∀ word, SignerSpelling.Spelling key word → ¬ List.IsInfix word part) ∧
    ∀ user pwd, plan.credentials.login = some (user,pwd) → pwd ≠ "" →
      ¬ List.IsInfix (utf8 pwd) part := by
  obtain ⟨_,_,_,_,_,_,safe⟩ := shown.stream
  obtain ⟨scan,pass⟩ := safe.intervals bs cut
  have protectedKey := pass.1 _ (.inl shown.signer)
  exact ⟨protectedKey.1,protectedKey.2 _ _ seen frag,
    fun _ _ login nonempty => CodeC10Intervals.password scan (by simp) seen frag login nonempty⟩

theorem writtenKey
    (shown : Released f d pair r tr plan tag raw)
    (cut : List.IsInfix bs raw) {j : Nat} {req : CanonicalRequest.Accepted}
    {input : WriterBody.Input} {delivery : BrowserSubmission.Delivery (r.p.context j)}
    (signed : WriterKey.Signed (p := r.p) r.d.users tag.key req input j delivery)
    (request : req.val = tag.request)
    {decode : Bytes → Option String} {prod : Bool} {a b : KeyContinuity.Reading}
    {key : String} {user : Nat} {out : KeyContinuity.Export}
    (loaded : KeyContinuity.Loaded decode prod a b key delivery)
    (clock : KeyContinuity.SameClock a b) (written : KeyContinuity.Published user key out)
    (source : plan.credentials.privateKey = decode a.raw) :
    tag.request = delivery.sent.req ∧
    SigningKeys.Projection.parse .secret (ClientEcho.Projection.signerKey key) =
        some (r.p.secret tag.key) ∧
    PrivateRecordPrivacy.TextSafe (r.p.secret tag.key) bs ∧
    ∀ stream ∈ [bs,OutputEscapes.decode bs],
      ¬ List.IsInfix (KeyContinuity.written out) stream ∧
      ¬ List.IsInfix (SigningBoundary.der (r.p.secret tag.key)) stream := by
  obtain ⟨_,_,_,_,_,_,safe⟩ := shown.stream
  have pass := CodeC10Intervals.accepted.mp (safe.intervals raw (by simp)).1 bs cut
  refine ⟨request.symm.trans signed.request,?_⟩
  simpa only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil] using
    WriterKey.protectedOutput signed loaded clock written source (PrivateCoverage.scan_iff.mp pass).2

open CoverPayment (shown sent)
theorem exampleBytes (cut : List.IsInfix bs shown)
    (seen : Reading bs view) (frag : List.IsInfix part view) :
    PrivateCoverage.Protected SignedExample.sk bs ∧
    (∀ word, SignerSpelling.Spelling SignedExample.sk word → ¬ List.IsInfix word part) ∧
    ¬ List.IsInfix (utf8 "opaque") part := by
  have safe := CoverState.funded.2.2
  obtain ⟨scan,pass⟩ := safe.intervals bs cut
  have used : CredentialBinding.Uses [sent] 0 :=
    .inl ⟨.browser CoverPayment.delivery,List.mem_cons_self⟩
  have protectedKey := pass.1 0 (.inl used)
  exact ⟨protectedKey.1,protectedKey.2 _ _ seen frag,
    CodeC10Intervals.password (user := "user") scan (by simp) seen frag rfl (by decide)⟩

open Lean in
run_elab do
  for name in #[`ReserveCredentials.eventsClosed, `ReserveCredentials.active,
      `ReserveCredentials.writtenKey, `ReserveCredentials.exampleBytes] do
    unless (← getConstInfo name).isTheorem do throwError "expected a theorem for {name}"

end ReserveCredentials
