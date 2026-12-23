/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverBrowser
import C10CoverContext

/-! Resolve the actual submitted request to a single approved
cover transfer and reconstruct the signed binary transaction. -/
namespace CoverPayment
open SoraSwap
open GuestCover (seed guest ctx payment)
open CodeC10ArgumentBrowser (prepare launch)
open IdentifierSamples (profile)
open AssetSignatures (all)
open AssetIntent (Ticket Valid)
open AssetPermit (Approval)
open PostedHistory (Policy batch Approved)
open GuestPrincipal (quantity)

set_option maxRecDepth 32768
set_option maxHeartbeats 15000000

def directory : MultiSigner.Directory := fun _ =>
  ⟨account,fun a => if a = address then some contract else none⟩

def resolution : AssetInstruction.Resolution 2 :=
  ⟨ctx.account,ctx.asset,
   { imported := fun _ _ => none
     accountAt := fun a k => if a = address ∧ k = "CoverAccount" then some 1 else none
     assetAt := fun a k => if a = address ∧ k = "CoverSettlementAsset" then some 7 else none
     subject := fun _ => none
     mapAt := fun _ _ _ => none
     observed := fun _ _ _ _ => none
     scale := fun _ => 28
     amountAt := fun _ _ _ _ _ => none }⟩

def ticket : Ticket :=
  ⟨0,delivery.sent.req,address,contract,method,
    ⟨"cover.policy_manager.fund_reserve",GuestArguments.params⟩,fields⟩

def approval : Approval 2 :=
  ⟨ticket,[.transfer (.fixed 7) .authority (.fixed 1) (.param "amount")]⟩

def config : Policy 2 :=
  ⟨SignedExample.network.bytes,directory,resolution,[approval]⟩

def invoke (allow : Ledger.Admit 2) : MultiSigner.Call 2 :=
  ⟨⟨seed.source,allow,[payment.op]⟩,some (0,accepted)⟩

theorem sender : resolution.account account = some 0 := by
  have same : account = Identifier.text 369 GuestCover.senderId := rfl
  simp only [resolution,GuestCover.ctx,same,↓reduceIte]

theorem requested : Valid config.network directory all ticket := by
  have eq : ticket.fields = delivery.wire.fields := decoded
  have net : delivery.sent.net = SignedExample.network := EdSentExample.network delivery.sent rfl
  refine ⟨congrArg RequestSigning.Projection.Network.bytes net,rfl,rfl,rfl,?_,?_,?_,?_,?_,rfl,
    GuestArguments.registered,?_⟩
  · rw [eq]; rfl
  · rw [eq]; rfl
  · rw [eq]; rfl
  · rw [eq]; rfl
  · change (if address = address then some contract else none) = _
    rw [ite_eq_left rfl]; rfl
  · rw [eq]
    change AssetPayload.read _ (some args) = some fields
    decide +kernel

theorem typed : AssetValues.decode ticket.args ticket.signature.params =
    some [("amount",.quantity quantity)] := by decide +kernel

theorem issue :
    approval.lines.mapM (AssetInstruction.issue resolution account [("amount",.quantity quantity)]) =
      some [payment.op] := by
  simp only [approval,List.mapM_cons,AssetInstruction.issue,AssetInstruction.Account.get,
    AssetInstruction.Asset.get,bind,Option.bind_some,sender]
  rfl

theorem approved (allow : Ledger.Admit 2) :
    Approved config (batch (invoke allow)) approval := by
  refine ⟨0,delivery.sent.req,rfl,rfl,?_,requested,?_⟩
  · simp [config,AssetPermit.matchesRequest,approval,ticket]
  · exact ⟨_,typed,issue⟩

theorem recovered : WriterBody.restore directory 0 delivery.sent.req = some ticket :=
  WriterBody.restored (approved (fun _ _ => true)) (req := accepted) rfl

theorem generated : MixedBinding.expected profile chain ticket = some (some record) := by
  decide +kernel

end CoverPayment
