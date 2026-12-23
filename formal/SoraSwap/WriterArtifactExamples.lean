/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.WriterArtifact
import SoraSwap.EscrowAuditExamples

/-!
Reuse the synthetic intent fill's browser body, nonce and signing tools.
Change the simulated and locally verified code hash to the digest of
four example bytes. The bytes are data, with no claim of executability.
-/
namespace SoraSwap.WriterArtifactExamples

open WriterArtifact (Snapshot pick review compared Selection Match)
open BrowserSubmission (Preparation Input Delivery)
open EscrowAuditExamples (policy approval issued)
open EscrowBrowser (accepted)
open BrowserExample (context)
open PermitFunding (people)
open DeploymentIntent (Deployment Contract Choice)
open DetachedSigning.Projection (digest)
open SignedExample (blake)

set_option exponentiation.threshold 512
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

def image : CanonicalRequest.Bytes := [73,86,77,1]

def code : CallBudget.Code :=
  ⟨"5458c9529a0353780b480b107aece5cde71a074f7b09c263e946f074aa1575f9",
    BrowserExample.code.abiHash⟩

theorem hash : CallArtifact.literal image = code.codeHash := by decide +kernel

def prep : Preparation :=
  let base := EscrowBrowser.prep .fill
  { base with
    stable := {base.stable with code := code}
    replies := base.replies.map fun r => {r with code := code} }

def exchange : Protocol.Exchange (digest blake) :=
  { EscrowBrowser.exchange .fill with
    draft := prep.draft
    code := code.codeHash
    artifact := code.codeHash
    reached := EscrowBrowser.reached .fill
    native := by
      intro h
      have prev := (EscrowBrowser.exchange .fill).native h
      exact prev }

def input : Input context :=
  { EscrowBrowser.input .fill with
    prep := prep
    native := fun _ _ => ⟨exchange,rfl⟩ }

theorem success : input.send = some (exchange,EscrowBrowser.wire .fill) := by
  have h := (Input.send_iff ..).mp (EscrowBrowser.success .fill)
  refine (Input.send_iff ..).mpr ⟨?_,h.2⟩
  have destination : input.attempt.destination = some BrowserExample.endpoint := by
    refine MutationConsent.key_iff.mpr ⟨?_,exchange.reached⟩
    exact (MutationConsent.key_iff.mp BrowserExample.destination).1
  unfold BrowserSignatures.record
  split
  · rename_i miss
    rw [destination] at miss
    contradiction
  rfl

def delivery : Delivery context := BodyCodec.delivery BrowserExample.concrete success
  ⟨by
     intro s h
     change some (EscrowBrowser.text .fill) = some s at h
     cases h
     decide +kernel,
   by change BodyCodec.framed (BrowserExample.writeFee BrowserExample.quoted); decide +kernel⟩

def ticket := (approval .fill).ticket

theorem signed : WriterKey.Signed (p := people) policy.users 0 (accepted .fill)
    (WriterBody.input ticket) 0 delivery := by
  have sent : SharedSafety.Released people 0 (accepted .fill) 0 delivery := by
    obtain ⟨sig,bound⟩ := BrowserSubmission.submitted delivery
    exact ⟨rfl,rfl,rfl,rfl,sig,bound,bound.evidence.signature⟩
  exact WriterKey.signedBy (EscrowAuditExamples.read .fill) sent rfl

def projectFile : ComparedImages.Image :=
  ⟨"artifacts/compiled/intents/settlement_router.to","49564d01"⟩

def record : Deployment :=
  ⟨"intents.settlement_router.deploy.json","testnet","intents.settlement_router",
    "intents.settlement_router","router",code⟩
def contract : Contract :=
  ⟨"intents.settlement_router","router","/project/" ++ projectFile.path,true,".ko",true,".to"⟩
def chosen : Choice := ⟨record,contract⟩
def snapshot : Snapshot :=
  ⟨"/project",[record],[contract],fun path => if path = contract.artifact then some image else none⟩

theorem captured : WriterArtifact.capture snapshot delivery := by
  let helper := fun path => decide (path = contract.artifact)
  refine ⟨helper,fun _ => code.codeHash,⟨rfl,rfl,fun _ _ => rfl⟩,?_⟩
  intro path yes
  have eq : path = contract.artifact := of_decide_eq_true yes
  subst path
  exact ⟨image,rfl,hash.symm⟩

theorem delivered : Match snapshot delivery ticket chosen image := by
  have directory : WriterArtifact.aligned snapshot policy.users ticket := by
    intro r mem _
    obtain rfl : r = record := List.mem_singleton.mp mem
    rfl
  obtain ⟨x,bs,ok⟩ := WriterArtifact.matched (issued .fill).valid rfl signed rfl captured directory
  have known : Selection snapshot "testnet" ticket code chosen image := by
    exact ⟨DeploymentIntent.selected.mp rfl,rfl,rfl,hash⟩
  obtain ⟨_,_,_,rfl,rfl⟩ := ok.selection.unique known rfl
  exact ok

theorem approved :
    review snapshot "testnet" ticket code image = some chosen ∧
    WriterArtifact.compare snapshot "testnet" ticket code projectFile = true := by
  have ok : Selection snapshot "testnet" ticket code chosen image := delivered.selection
  exact ⟨WriterArtifact.reviewed.mpr ok,ok.comparison.mpr ⟨rfl,rfl⟩⟩

theorem changed :
    review snapshot "testnet" ticket code [73,86,77,2] = none ∧
    WriterArtifact.compare snapshot "testnet" ticket code
      {projectFile with hex := "49564d02"} = false ∧
    WriterArtifact.compare snapshot "testnet" ticket code
      {projectFile with path := "artifacts/compiled/intents/other.to"} = false := by
  have ok : Selection snapshot "testnet" ticket code chosen image := delivered.selection
  refine ⟨ok.different (by decide),Bool.eq_false_iff.mpr ?_,Bool.eq_false_iff.mpr ?_⟩
  · intro yes
    exact (by decide : ArgumentHash.hex image ≠ "49564d02") (ok.comparison.mp yes).2
  · intro yes
    exact (by decide : contract.artifact ≠ "/project/" ++ "artifacts/compiled/intents/other.to")
      (ok.comparison.mp yes).1

theorem rejected :
    pick snapshot "testnet" ticket {code with abiHash := "other"} = none ∧
    pick {snapshot with read := fun _ => none} "testnet" ticket code = none ∧
    pick {snapshot with deployments := [record,record]} "testnet" ticket code = none := by
  exact ⟨rfl,rfl,rfl⟩

end SoraSwap.WriterArtifactExamples
