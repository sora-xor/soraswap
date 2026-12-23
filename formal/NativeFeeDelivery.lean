/- SPDX-License-Identifier: Apache-2.0 -/
import NativeTransactionFees
import SoraSwap.FeeDelivery

/-! Apply the native stored-row and wallet result to the same signed
charge limits, owner and ordered trace as the delivery proof. -/
namespace SoraSwap.NativeFeeDelivery

open SigningFiles (Bytes)
open FeeDelivery (Registration Contract authority)
open NativeTransactionFees (Receipt events)
open ManifestSigning (Tools Job Post)
open ManifestFees (Quote)
open Ledger (Admit State)
open BrowserSubmission (Delivery)

variable {n : Nat} {m : NativeScale.Layout n} {w v : Iroha.Ledger} {s t : State n}
  {l : FeeLedger.Layout n} {auth : Admit n} {b : FeeLimits.Bill} {cfg : FeeAssessment.Config}
  {h : FeeDelivery.PinHost} {j : Job} {post : Post} {q : Quote} {file : Bytes} {tools : Tools}
  {x : FeeDelivery.Manifest} {cost : Nat}

def payment (h : FeeDelivery.PinHost) (cost : Nat) : Option FeeLedger.Storage :=
  some ⟨h.currency,cost⟩

theorem publication (sent : ManifestSigning.submit tools j file q = some post)
    (live : Registration h j post x cost cfg b l s t auth) (prior : NativeScale.Matches m s w)
    (native : Iroha.replay (events m l (payment h cost) b) w = .ok v) :
    FeeDelivery.Published h j post q x cost cfg b l s t ∧
    Receipt m l j.pin.authority (payment h cost) b q.components s t w v := by
  have done := FeeDelivery.publication sent live
  have pass := done.checked.limits
  rw [done.signed.1] at pass
  have owned := live.payer
  rw [done.payload] at owned
  exact ⟨done,NativeTransactionFees.reconcile prior live.moved native owned done.signed.2.1 pass⟩

theorem custody {a : KeyCustody.Staged} {k : SigningBoundary.Seed} {o : ManifestReceipt.Output}
    (link : ManifestReceipt.Linked tools j q post k a o)
    (live : Registration h j post x cost cfg b l s t auth) (prior : NativeScale.Matches m s w)
    (native : Iroha.replay (events m l (payment h cost) b) w = .ok v) :
    ManifestReceipt.Protected k o ∧ ManifestSigning.Bound tools j.pin k ∧
    Receipt m l j.pin.authority (payment h cost) b q.components s t w v := by
  have sent := ManifestSigning.submitted.mpr ⟨k,link.file,link.sent⟩
  exact ⟨link.guards,link.authority,(publication sent live prior native).2⟩

variable {c : SignedCalls.Context} {p : IdSyntax.Profile} {chain : UInt16} {d : Delivery c}
    {ticket : AssetIntent.Ticket} {vs : AssetValues.Values} {sig : String} {image fee : Bytes}
    {args : Option Bytes} {ch : FeeDelivery.CallHost}

theorem browser (signed : PayloadReceipt.Signed p chain d ticket vs sig image args fee)
    (live : Contract ch d cfg b l s t auth) (prior : NativeScale.Matches m s w)
    (native : Iroha.replay (events m l none b) w = .ok v) :
    authority d = AccountHeader.identifier (EdPublic.derive c.sk).val ∧
    FeeBrowser.Authentic d.prep.stable.fee ∧
    Receipt m l (authority d) none b (FeeBrowser.limits d.prep.stable.fee) s t w v := by
  obtain ⟨owner,good,checked,_⟩ := FeeDelivery.browser signed live
  obtain ⟨eq,same,_,canonical⟩ := FeeBrowser.recover signed
  have pass := checked.limits
  rw [same] at pass
  have paid := NativeTransactionFees.reconcile prior live.moved native live.payer canonical pass
  rw [eq] at paid
  exact ⟨owner,good,paid⟩

end SoraSwap.NativeFeeDelivery
