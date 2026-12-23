/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PayloadDisclosure

/-! Fail closed on reconstruction errors, byte changes and inconsistent public projections. Comparisons do not use signature or hash injectivity. -/
namespace SoraSwap.PayloadControls

open IdSyntax (Profile)
open BrowserSubmission (Delivery)
open SignedCalls (Context)
open AssetIntent (Ticket)
open AssetValues (Values)
open NoritoChecksum (Bytes)
open PayloadBinding (Certificate inspect rebuild parts)
open CallPayload (Parts bare restore)
open PayloadDisclosure (fromMetadata)
open PayloadReceipt (Signed)

variable {c : Context} {p : Profile} {chain : UInt16} {d : Delivery c} {t : Ticket} {vs : Values}
  {sig : String} {image : Bytes} {x : Parts}

theorem failure (no : rebuild p chain d t image = none) : inspect p chain d t image = false := by
  rw [inspect,no]; rfl

theorem mismatch (expected : rebuild p chain d t image = some x)
    (bad : bare x ≠ d.exchange.localPayload ∨ bare x ≠ d.exchange.draft.payload) :
    inspect p chain d t image = false := by
  rw [inspect,expected,Option.any_some,decide_eq_false_iff_not]
  rintro ⟨a,b⟩
  exact bad.elim (fun h => h a) (fun h => h b)

theorem identity (yes : inspect p chain d t image = true) :
    d.exchange.localPayload = d.exchange.draft.payload := by
  simp only [inspect,Option.any_eq_true,decide_eq_true_eq] at yes
  obtain ⟨_,_,a,b⟩ := yes
  exact a.symm.trans b

theorem disagreement (cert : Certificate chain d t vs sig)
    (bad : fromMetadata d.exchange.draft.payload ≠ ArgumentObject.bytes t.args ∨
      (restore d.exchange.draft.payload).network ≠ t.request.network ∨
      (restore d.exchange.draft.payload).authority ≠ AccountHeader.identifier (EdPublic.derive c.sk).val ∨
      (restore d.exchange.draft.payload).created ≠ d.prep.stable.created ∨
      (restore d.exchange.draft.payload).ttl ≠ 900000 ∨
      PayloadFee.recover (restore d.exchange.draft.payload).fee ≠
        (d.prep.stable.gas,PayloadFee.rows d.prep.stable.fee)) :
    inspect p chain d t image = false := by
  cases check : inspect p chain d t image with
  | false => rfl
  | true =>
    obtain ⟨_,_,ok⟩ := (PayloadReceipt.exact cert).mp check
    rw [PayloadDisclosure.restored ok] at bad
    rcases bad with h | h | h | h | h | h
    · exact False.elim (h (PayloadDisclosure.metadata ok))
    · exact False.elim (h ok.network.1)
    · exact False.elim (h ok.owner)
    · exact False.elim (h rfl)
    · exact False.elim (h ok.ttl.1)
    · exact False.elim (h ok.limits)

theorem changed {fee : Bytes} {args : Option Bytes} (ok : Signed p chain d t vs sig image args fee)
    (candidate : Parts) (valid : CallPayload.Fits candidate)
    (different : candidate ≠ parts d t image args fee) :
    bare candidate ≠ d.exchange.draft.payload := by
  rw [← ok.linked.submitted,Ne,CallPayload.unique valid ok.linked.fits]
  exact different

theorem noncanonical {t : PayloadCharge.Terms} (fraction : t.scale ≠ 0)
    (zero : t.mantissa % 10 = 0) : PayloadCharge.build t = none := by
  simp [PayloadCharge.build,fraction,zero]

end SoraSwap.PayloadControls
