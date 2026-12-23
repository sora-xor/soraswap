/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrivatePosition
import SoraSwap.I105Horner

/-!
Relate the observed native signer read, the specific request body and
the account identifier recovered by the grouped I105 conversion.
The payment check supplies its own chain discriminant. The observed
converter and native parser have to agree with it.
-/
namespace SoraSwap.PrivateAuthority

open BrowserSubmission (Delivery Bound)
open CanonicalRequest (Accepted)
open CredentialBinding (Derive Confirmed)
open CredentialReads (Reads)
open PrivateHistory (Observation)
open PrivateSelection (Material config Chosen agrees)
open I105Horner.Projection (nativeText)
open I105Readings.Projection (decode)
open Authority.Projection (authority)
open AccountHeader (identifier)
open SignerTimeline (Population Event)

variable {p : Population} {derive : Derive} {xs : List (Observation p)}
  {pre post : List (Event p)} {j : Nat} {delivery : Delivery (p.context j)}
  {req : Accepted} {sig : String} {chain : UInt16} {a : Material}

structure Checked (derive : Derive) (xs : List (Observation p)) (i j : Nat)
    (delivery : Delivery (p.context j)) (req : Accepted) (chain : UInt16)
    (a : Material) : Prop where
  position : xs[i]? = some (.browser j delivery a)
  selected : Chosen a (p.secret j)
  stable : agrees a delivery.input.secret = true
  pair : a.publicKey = derive (p.secret j)
  controller : p.verification j = a.publicKey
  native : Reads derive delivery chain chain (config a)
  exactRead : Authority.Exact delivery chain chain (CredentialReads.borrow derive (config a))
  body : p.fields j req.val.body "authority" = some (nativeText chain (identifier a.publicKey.val))
  text : delivery.exchange.selected = nativeText chain (identifier a.publicKey.val)
  parsed : decode chain delivery.exchange.selected = some (identifier a.publicKey.val)
  account : delivery.wire.headers.account = AccountHeader.encode a.publicKey.val

theorem observe (hit : PrivatePosition.At derive xs pre j delivery post)
    (released : req.val = delivery.sent.req) (bound : Bound delivery sig)
    (signed : Confirmed derive delivery.sent sig)
    (header : p.fields j req.val.body "authority" = some (authority chain (derive (p.secret j)))) :
    ∃ material, Checked derive xs pre.length j delivery req chain material := by
  obtain ⟨l,r,m,split,before,_,chosen,pair,stable,first,last,reads⟩ := hit
  have exactRead := (CredentialReads.delivered reads).1
  have pub : p.verification j = m.publicKey := signed.profile.trans pair.symm
  have account : delivery.exchange.selected = authority chain (derive (p.secret j)) := by
    rw [released] at header
    exact bound.selected.trans (Option.some.inj (bound.authority.symm.trans header))
  have same : first = chain := (Authority.agree (exactRead.selected.symm.trans account)).1
  have other : last = chain := exactRead.discriminant.symm.trans same
  subst first last
  have grouped := I105Horner.authority chain m.publicKey
  have rendered : delivery.exchange.selected = nativeText chain (identifier m.publicKey.val) := by
    rw [grouped.1,pair,account]
  refine ⟨m,PrivatePosition.indexed split before,chosen,stable,pair,pub,reads,
    exactRead,?_,rendered,?_,?_⟩
  · rw [grouped.1,pair,header]
  · rw [rendered]; exact grouped.2
  · rw [← pub]; exact exactRead.header

theorem unique {i : Nat} {b : Material} {other : UInt16}
    (one : Checked derive xs i j delivery req chain a)
    (two : Checked derive xs i j delivery req other b) :
    a = b ∧ chain = other := by
  have eq := one.position.symm.trans two.position
  cases eq
  exact ⟨rfl,(Authority.agree (one.exactRead.selected.symm.trans two.exactRead.selected)).1⟩

theorem network {i : Nat} {cli native : UInt16}
    (ok : Checked derive xs i j delivery req chain a)
    (read : Reads derive delivery cli native (config a)) :
    cli = chain ∧ native = chain := by
  have loaded := (CredentialReads.delivered read).1
  have same := (Authority.agree (loaded.selected.symm.trans ok.exactRead.selected)).1
  exact ⟨same,loaded.discriminant.symm.trans same⟩

end SoraSwap.PrivateAuthority
