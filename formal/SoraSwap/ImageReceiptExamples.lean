/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ImageReceipt
import SoraSwap.ImageData
import SoraSwap.WriterArtifactExamples
import SoraSwap.EscrowWriter

/-!
A synthetic intent fill has two payments, both from the same local
helper. Use the checked-in path and operand tables, the offer funded in
EscrowWriter and the four sample bytes from WriterArtifactExamples.
The singleton catalog illustrates the joins. It does not attest to a
compiler run, executable program, live deployment or signing device.
-/
namespace SoraSwap.ImageReceiptExamples
open WriterArtifactExamples (image code delivery ticket projectFile snapshot chosen)
open EscrowAuditExamples (issued ops funded paid)
open EscrowPostedExamples (allow unit)
open EscrowBrowser (accepted)
open EscrowWriter (audit model)
open PermitFunding (people)
open ImageData (Capture)
open ImageEvidence (Instance Reply)
open AssetBindings (all)
open AssetPath (Rule)

set_option exponentiation.threshold 512
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def spec : ImageCatalog.Spec := ⟨⟨"intents","settlement_router"⟩,[]⟩
def reports : List ComparedImages.Report := [⟨projectFile,[]⟩]
def router : Instance :=
  ⟨"intents.settlement_router","intents.settlement_router",1,code⟩
def reply : Reply := ⟨SignedExample.network.bytes,1,code.codeHash,"49564d01"⟩
def observation : Capture := ⟨SignedExample.network.bytes,[⟨router,[]⟩],[reply]⟩
def world := ImageData.snapshot observation

theorem catalog : ImageCatalog.Catalog [spec] [projectFile] reports :=
  ImageCatalog.certify (by decide +kernel) rfl
    (ComparedImages.closed [] (by decide +kernel) rfl rfl rfl)

theorem observed : ImageData.Verified [spec] [projectFile] observation :=
  ImageData.verify_iff.mp (by decide +kernel)

theorem origin : ImagePrediction.Origin [spec] [projectFile] world ticket router spec projectFile :=
  ⟨⟨List.mem_cons_self,List.mem_cons_self,rfl,List.mem_cons_self,rfl,rfl⟩,rfl,rfl,rfl,by decide +kernel⟩

theorem pass : ImageReceipt.verify [spec] [projectFile] world snapshot delivery ticket = true := by
  exact List.any_eq_true.mpr ⟨router,List.mem_cons_self,Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true ⟨rfl,rfl⟩,List.any_eq_true.mpr ⟨spec,List.mem_cons_self,Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true rfl,List.any_eq_true.mpr ⟨projectFile,List.mem_cons_self,
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,WriterArtifactExamples.approved.2⟩⟩⟩⟩⟩⟩

def fill : Rule :=
  ⟨⟨"intents.settlement_router.fill_intent",true,.assetOps,
    .both (.write .transfer) (.both (.write .transfer) (.write .transfer))⟩,
    AssetRoutes.«intents.settlement_router.fill_intent»⟩

def env := SourceAudit.fromModel audit (model [fill.entry] [fill]) (fun _ => none)

theorem restored : WriterBody.restore env.users 0 (accepted .fill).val = some ticket :=
  WriterBody.restored (PostedHistory.lookup_iff.mp (EscrowAuditExamples.selected .fill))
    (EscrowAuditExamples.tagged .fill)

theorem pinned : ImagePrediction.check world env 0 (accepted .fill).val = true := by
  rw [ImagePrediction.check,restored,Option.any_some]
  decide +kernel

private def direct (i : Nat) (src : AssetPrincipal.Source) :=
  match src with
  | .signer => some (AssetOperands.Operand.account (0 : Fin 3))
  | other => AssetPrincipal.read env.resolve ticket i other

theorem priced : SourceBatch.quote env.model env.users env.resolve env.tick ticket =
    some (ops .fill) := by
  have actor : ticket.fields "authority" = some "alice" := (issued .fill).valid.authority
  have signer (i : Nat) : AssetPrincipal.read env.resolve ticket i = direct i := by
    funext src
    cases src <;> try rfl
    simp only [direct,AssetPrincipal.read,actor]; rfl
  change SourceBatch.build env.model env.resolve ticket 0
    [AmountConsistencyExamples.site 1,AmountConsistencyExamples.site 2] = _
  simp only [SourceBatch.build,SourceBatch.line]
  delta SourceWrite.emit SourceWrite.account SourceWrite.principal
  simp only [signer]
  decide +kernel

theorem parsed : SourceValidity.Parsed env 0 (accepted .fill).val (ops .fill) ticket fill :=
  ⟨restored,(issued .fill).valid,List.mem_cons_self,rfl,
    (AssetPath.exact_sites ..).mp (by decide +kernel),priced,EscrowWriter.aligned .fill⟩

theorem predicted : SourceBatch.predict env 0 (accepted .fill).val = some (ops .fill) :=
  SourceValidity.iff_parsed.mpr ⟨ticket,fill,parsed⟩

private theorem unique (u : AssetIntent.Ticket)
    (ok : AssetIntent.Valid env.network env.users AssetSignatures.all u)
    (key : u.key = 0) (req : u.request = (accepted .fill).val) : u = ticket := by
  have fields : WriterBody.decode env.users u.key u.request.body = some (WriterBody.input u) := by
    change WriterBody.parse env.users u.key (u.fields _) (u.fields _) (u.fields _) (u.fields _) = _
    have name := ok.name
    unfold AssetIntent.Ticket.root at name
    simp only [WriterBody.parse,ok.authority,ne_eq,not_true_eq_false,ite_false,ok.address,ok.entry,
      Option.bind_eq_bind,Option.bind_some,ok.resolver,← name,WriterBody.declared _ ok.declared,ok.read]
    rfl
  have entry : BodyCodec.decode u.request.body "entrypoint" = some u.method := ok.entry
  have same : WriterBody.restore env.users u.key u.request = some u := by
    simp only [WriterBody.restore,fields,WriterBody.input,ok.resolver,entry,
      Option.bind_eq_bind,Option.bind_some]
    rfl
  rw [key,req,restored] at same
  exact (Option.some.inj same).symm

theorem source : SourceValidity.Result env 0 (accepted .fill).val (ops .fill) ticket fill := by
  have bindings : AssetBinding.Complete [fill] AssetSignatures.all all :=
    AssetBinding.checked (by decide +kernel)
  have ready := parsed
  have safe := (AssetPayload.read_iff (s := ticket.signature) (by decide +kernel)).mp ready.valid.read
  refine ⟨ready,⟨rfl,rfl⟩,unique,⟨safe.2,by decide +kernel⟩,List.mem_cons_self,
    fun _ h _ => List.mem_singleton.mp h,rfl,?_,?_,fun _ _ _ => ready.locate bindings⟩
  · exact fill.allowed (by decide +kernel) ready.runs
  intro o h
  simp only [ops,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> rfl

private def localCall (c : AssetBinding.Call) :=
  decide (AssetBindings.owners.lookup c.target = some ticket.contract)

private theorem frames {calls : List AssetBinding.Call} (localOnly : calls.all localCall = true) :
    ImageFrames.Covers [spec] [projectFile] reports world env.resolve.storage projectFile
      ⟨ticket.address,none⟩ ticket.signature.root ticket.contract calls := by
  intro before after split
  rw [split,List.all_append] at localOnly
  have localPrefix := (Bool.and_eq_true_iff.mp localOnly).1
  have same (name : String) (label : AssetBindings.owners.lookup name = some ticket.contract) :
      AssetFrame.follow env.resolve.storage ⟨ticket.address,none⟩ ticket.contract before =
        some ⟨ticket.address,none⟩ ∧
      AssetBindings.owners.lookup (AssetOperands.writer name before) = some ticket.contract := by
    clear split localOnly
    induction before generalizing name with
    | nil => exact ⟨rfl,label⟩
    | cons c rest ih =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp localPrefix
      have hit := of_decide_eq_true head
      obtain ⟨dst,owner⟩ := ih tail c.target hit
      exact ⟨by simp [AssetFrame.follow,hit,dst],owner⟩
  obtain ⟨dst,owner⟩ := same _ origin.label
  exact ⟨_,ticket.contract,dst,owner,router,spec,projectFile,origin.bound,origin.target,origin.owner,.here⟩

theorem checked : ImagePrediction.Result [spec] [projectFile] reports world env 0
    (accepted .fill).val (ops .fill) ticket fill router spec projectFile := by
  refine ⟨source,origin,⟨_,List.mem_cons_self,rfl,rfl⟩,?_⟩
  intro first o last cut
  obtain ⟨_,_,_,_,l,site,_,b,_,_,split,index,_,read,_,_,_,_,_,matched,principal,amount⟩ :=
    source.locations _ _ _ cut
  have same : (env.model.word ticket).all (fun s =>
      (AssetBinding.bind env.model.functions s).any (fun x => x.calls.all localCall)) = true :=
    by decide +kernel
  have atSite := List.all_eq_true.mp same site (by rw [split]; simp)
  simp only [read,Option.any_some] at atSite
  refine ⟨site,b,?_,read,matched,principal,amount,frames atSite⟩
  rw [split,← index,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem released : ImageReceipt.Released (p := people) world snapshot env 0 (accepted .fill)
    ticket router projectFile 0 delivery chosen image := by
  have sent : SharedSafety.Released people 0 (accepted .fill) 0 delivery := by
    obtain ⟨sig,bound⟩ := BrowserSubmission.submitted delivery
    exact ⟨rfl,rfl,rfl,rfl,sig,bound,bound.evidence.signature⟩
  have directory : WriterArtifact.aligned snapshot env.users ticket := by
    intro r mem _
    obtain rfl : r = WriterArtifactExamples.record := List.mem_singleton.mp mem
    rfl
  obtain ⟨choice,bytes,h⟩ := ImageReceipt.released catalog observed.accepted checked sent rfl
    WriterArtifactExamples.captured directory pass
  obtain ⟨_,_,_,rfl,rfl⟩ :=
    h.selection.selection.unique WriterArtifactExamples.delivered.selection rfl
  exact h

/-- These three captures are internally consistent. Only the join to
    the request or the simulation reveals the mismatch. -/
def otherNetwork : Capture :=
  let n := List.replicate 32 (53 : UInt8)
  { observation with network := n, artifacts := [{reply with network := n}] }

def otherAbi : Capture :=
  let changed := {code with abiHash := String.ofList (List.replicate 64 'd')}
  { observation with bindings := [⟨{router with code := changed},[]⟩] }

def otherAddress : Capture :=
  { observation with bindings := [⟨{router with address := "alternate"},[]⟩] }

theorem rejectedAddress :
    ImageData.Verified [spec] [projectFile] otherAddress ∧
    ImagePrediction.check (ImageData.snapshot otherAddress) env 0 (accepted .fill).val = false ∧
    ImageReceipt.verify [spec] [projectFile] (ImageData.snapshot otherAddress) snapshot
      delivery ticket = false := by
  refine ⟨ImageData.verify_iff.mp (by decide +kernel),?_,by decide +kernel⟩
  rw [ImagePrediction.check,restored,Option.any_some]
  decide +kernel

theorem rejectedNetwork :
    ImageData.Verified [spec] [projectFile] otherNetwork ∧
    ImagePrediction.check (ImageData.snapshot otherNetwork) env 0 (accepted .fill).val = false := by
  refine ⟨ImageData.verify_iff.mp (by decide +kernel),?_⟩
  rw [ImagePrediction.check,restored,Option.any_some]
  decide +kernel

theorem rejectedAbi :
    ImageData.Verified [spec] [projectFile] otherAbi ∧
    ImageReceipt.verify [spec] [projectFile] (ImageData.snapshot otherAbi) snapshot
      delivery ticket = false := by
  refine ⟨ImageData.verify_iff.mp (by decide +kernel),?_⟩
  decide +kernel

theorem rejectedBytes :
    ImageData.verify [spec] [projectFile]
      {observation with artifacts := [{reply with hex := "49564d02"}]} = false ∧
    ImageReceipt.verify [spec] [{projectFile with hex := "49564d02"}] world snapshot
      delivery ticket = false := by
  refine ⟨by decide +kernel,?_⟩
  simp only [ImageReceipt.verify,world,ImageData.snapshot,observation,List.map_cons,List.map_nil,
    List.any_cons,List.any_nil,Bool.or_false]
  exact Bool.and_eq_false_iff.mpr (.inr (Bool.and_eq_false_iff.mpr
    (.inr (Bool.and_eq_false_iff.mpr (.inr WriterArtifactExamples.changed.2.1)))))

/-- The host admits the first payment and denies the fee leg. -/
def denyFee : Ledger.Admit 3 := fun _ op =>
  decide (LedgerScale.amount op.action ≠ unit)

theorem settlement :
    let predictedOps := SourceBatch.predict env 0 (accepted .fill).val
    predictedOps.bind (Ledger.run allow funded.ledger) = some paid.ledger ∧
    paid.ledger.balance 10 0 = funded.ledger.balance 10 0 + 11 * unit ∧
    paid.ledger.balance 10 1 + 11 * unit = funded.ledger.balance 10 1 ∧
    paid.ledger.supply 10 = funded.ledger.supply 10 ∧
    paid.ledger.balance 20 = funded.ledger.balance 20 ∧
    (predictedOps.bind fun os => Ledger.run denyFee funded.ledger (os.take 1)).isSome = true ∧
    predictedOps.bind (Ledger.run denyFee funded.ledger) = none ∧
    predictedOps.map (Ledger.commit denyFee funded.ledger) = some funded.ledger := by
  rw [predicted]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end SoraSwap.ImageReceiptExamples
