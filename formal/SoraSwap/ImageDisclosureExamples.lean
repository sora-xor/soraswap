/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ImageDisclosure
import SoraSwap.ImageSummaryExamples

/-!
This local comparison uses a synthetic router and four data bytes.
Different signed message inputs can have the same image notice. A
notice alone provides neither authorization nor proof of a signature.
-/
namespace SoraSwap.ImageDisclosureExamples
open ImageDisclosure (Notice view project check notices)
open ImageSummary (Single)
open ImageSummaryExamples (summary expanded postedSummary)
open ImageReceiptExamples (env spec world restored)
open ImageInspectionExamples (key sent history)
open WriterArtifactExamples (code snapshot projectFile ticket)
open EscrowAuditExamples (funded)
open CanonicalRequest (Bytes Request signed)

set_option exponentiation.threshold 512
set_option maxRecDepth 16384
set_option maxHeartbeats 800000

def notice : Notice :=
  ⟨SignedExample.network.bytes,"intents.settlement_router","intents.settlement_router",
    "intents.settlement_router.fill_intent",
    ⟨⟨"testnet","intents.settlement_router",code⟩,code.codeHash,code.codeHash⟩⟩

private theorem restoredSingle :
    WriterBody.restore summary.expand.directory summary.request.1 summary.request.2 = some ticket := by
  rw [expanded]
  exact (SourceDirectory.same (ImageReview.lookup (log := [sent 0]) (key := key) env.users)).symm.trans
    restored

private theorem projectSome {a : Single} {t : AssetIntent.Ticket}
    (ok : WriterBody.restore a.expand.directory a.request.1 a.request.2 = some t) :
    project (some a) = some (view t a.row) := by
  simp [project,ok]

theorem disclosed : project (some summary) = some notice :=
  projectSome restoredSingle

theorem posted : notices env.users funded.ledger history = [some notice] := by
  rw [notices,postedSummary,List.map_cons,List.map_nil,disclosed]

theorem accepted : check [spec] [projectFile] world snapshot (some notice) = true := by
  rw [← disclosed,ImageDisclosure.exact]
  exact ImageSummaryExamples.accepted

def retime (time : Nat) (nonce : Bytes) : Single :=
  {summary with request := (key.1,{key.2 with timestamp := time,nonce := nonce})}

private theorem copied {users : MultiSigner.Directory} {k : Nat} {a b : Request}
    {t : AssetIntent.Ticket} (read : WriterBody.restore users k a = some t)
    (same : b.body = a.body) :
    WriterBody.restore users k b = some {t with request := b} := by
  obtain ⟨f,parsed,next⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,address,last⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,method,done⟩ := Option.bind_eq_some_iff.mp last
  cases done
  simp only [WriterBody.restore,same,parsed,address,method,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem timing (time : Nat) (nonce : Bytes) :
    project (some (retime time nonce)) = some notice := by
  let b := retime time nonce
  have read : WriterBody.restore b.expand.directory b.request.1 b.request.2 =
      some {ticket with request := b.request.2} := copied (b := b.request.2) restoredSingle rfl
  exact projectSome read

theorem distinctMessages (sha : Bytes → Bytes) :
    let later := retime (key.2.timestamp + 1) key.2.nonce
    signed sha later.request.2 ≠ signed sha summary.request.2 ∧
    project (some later) = project (some summary) := by
  intro later
  have current : CanonicalRequest.Valid summary.request.2 := (EscrowBrowser.accepted .fill).property
  have changed : CanonicalRequest.Valid later.request.2 :=
    ⟨current.networkSize,current.pathClean,current.noncePrintable⟩
  refine ⟨?_,(timing _ _).trans disclosed.symm⟩
  intro eq
  have impossible : key.2.timestamp + 1 = key.2.timestamp :=
    ((CanonicalRequest.signed_iff changed current sha).mp eq).2.2.2.2.2.1
  omega

def withBody (account : String) (body : String) : Single :=
  {summary with account := account, request := (key.1,{key.2 with body := body.toUTF8.data.toList})}

def alternate : Single :=
  withBody "bob" ("{\"authority\":\"bob\",\"contract_address\":\"intents.settlement_router\"," ++
    "\"entrypoint\":\"fill_intent\",\"payload\":{\"intent_id\":\"another\",\"amount_out\":\"7\"}}")

/-- The public file comparison cannot authenticate this unsigned body. -/
theorem changedFields :
    alternate.account ≠ summary.account ∧
    BodyCodec.decode alternate.request.2.body "payload" ≠ BodyCodec.decode summary.request.2.body "payload" ∧
    BodyCodec.decode alternate.request.2.body "signature_b64" = none ∧
    project (some alternate) = some notice ∧
    check [spec] [projectFile] world snapshot (project (some alternate)) = true := by
  have same : project (some alternate) = some notice := by decide +kernel
  refine ⟨by decide,?_,by decide +kernel,same,by rw [same]; exact accepted⟩
  have original : AssetPayload.encode ticket.args = BodyCodec.decode summary.request.2.body "payload" :=
    ImageReceiptExamples.source.payload.1
  rw [← original]
  decide +kernel

theorem omitted :
    project none = none ∧ project (some (withBody "alice" "{")) = none ∧
    check [spec] [projectFile] world snapshot none = false := by
  decide +kernel

theorem wrongTarget :
    check [spec] [projectFile] world snapshot (some {notice with address := "alternate"}) = false ∧
    check [spec] [projectFile] world snapshot (some {notice with network := []}) = false ∧
    check [spec] [projectFile] world snapshot
      (some {notice with method := "dlmm.dlmm_pool.seed_bin"}) = false := by
  decide +kernel

theorem changedFile : check [spec] [{projectFile with hex := "49564d02"}] world snapshot
    (some notice) = false := by
  rw [ImageDisclosure.check,Option.any_some,ImageDisclosure.verify]
  apply Bool.and_eq_false_iff.mpr
  right
  rw [ImageDisclosure.compare]
  apply Bool.and_eq_false_iff.mpr
  right
  simp only [world,ImageData.snapshot,ImageReceiptExamples.observation,List.map_cons,List.map_nil,
    List.any_cons,List.any_nil,Bool.or_false]
  exact Bool.and_eq_false_iff.mpr (.inr (Bool.and_eq_false_iff.mpr
    (.inr (Bool.and_eq_false_iff.mpr (.inr WriterArtifactExamples.changed.2.1)))))

end SoraSwap.ImageDisclosureExamples
