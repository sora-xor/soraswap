/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ContractOrigin
import SoraSwap.PayloadCapacity

/-! A contract's deployment network and deployer are distinct from the
caller's network and key. Link them only through explicit observations. -/
namespace SoraSwap.ContractTarget

open ContractOrigin (Deployment address)
open ContractLiteral (Shape)
open NoritoChecksum (Bytes)
open AssetIntent (Ticket)
open SignedCalls (Context)
open BrowserSubmission (Delivery)
open PayloadCapacity (Accepted)
open PayloadBinding (Certificate rebuild)
open CallPayload (bare)

variable {c : Context} {profile : IdSyntax.Profile} {chain : UInt16} {d : Delivery c}
  {t : Ticket} {vs : AssetValues.Values} {sig : String} {image : Bytes} {x y : Deployment}

def Confirmed (d : Delivery c) (t : Ticket) (x : Deployment) :=
  ContractOrigin.Valid x ∧ x.network = d.sent.req.network ∧ address x = t.address

theorem prepared (cert : Certificate chain d t vs sig) (ok : Confirmed d t x) :
    address x = d.prep.stable.target.address ∧
    x.network = t.request.network ∧
    c.fields t.request.body "contract_address" = some (address x) := by
  have input := cert.target.mixed.input
  have equal := ok.2.2.trans cert.target.address
  exact ⟨equal,by rw [input,ok.2.1],by rw [input,equal]; exact cert.browser.address⟩

theorem space (one : Confirmed d t x) (two : Confirmed d t y) : x.space = y.space :=
  ((ContractOrigin.same one.1 two.1).mp (one.2.2.trans two.2.2.symm)).1

theorem domain (cert : Certificate chain d t vs sig) (target : Shape t.address) :
    (∃ r, rebuild profile chain d t image = some r) ↔ Accepted profile chain d vs image :=
  PayloadCapacity.exact cert (ContractLiteral.length target)

theorem receipt (cert : Certificate chain d t vs sig) (origin : Confirmed d t x)
    (ok : Accepted profile chain d vs image)
    (native : ∀ r, rebuild profile chain d t image = some r → bare r = d.exchange.localPayload) :
    d.exchange.draft.payload.length ≤ 13660 ∧
      ∃ a f, PayloadReceipt.Signed profile chain d t vs sig image a f ∧
        c.fields t.request.body "contract_address" = some (address x) ∧
        (PayloadBinding.parts d t image a f).network = x.network := by
  have width := (ContractOrigin.read x).2
  rw [origin.2.2] at width
  obtain ⟨size,a,f,yes⟩ := PayloadCapacity.receipt cert width ok native
  exact ⟨size,a,f,yes,(prepared cert origin).2.2,origin.2.1.symm⟩

end SoraSwap.ContractTarget
