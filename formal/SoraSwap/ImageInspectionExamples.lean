/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ImageReview
import SoraSwap.ImageReceiptExamples

/-!
Inspect the synthetic fill at its funded ledger state. Both browser
profiles use the same verification key. The earlier browser fixture
sends the very same request with a different simulated image. A later
send from that profile must therefore fail the all-sends check.
-/
namespace SoraSwap.ImageInspectionExamples
open WriterArtifactExamples (ticket delivery snapshot projectFile record)
open ImageReceiptExamples (spec env world restored pinned pass)
open EscrowBrowser (accepted)
open EscrowAuditExamples (funded invoke)
open ImageInspection (observed inspect aligned check)
open SignerTimeline (Event)
open MultiSigner (Step)
open PermitFunding (people)

set_option exponentiation.threshold 512
set_option maxRecDepth 16384
set_option maxHeartbeats 800000

def key : RequestBook.Ticket := (0,(accepted .fill).val)
def sent (j : Nat) : Event people := .send j (.browser delivery)
def mismatch : Event people := .send 1 (.browser (EscrowBrowser.delivery .fill))
def unrelated : Event people := .send 0 (.browser (EscrowBrowser.delivery .deposit))
def history : List (Step people 3) := [.observe (sent 0),.invoke (invoke .fill)]

theorem localImage : observed snapshot delivery = true := by
  obtain ⟨_,_,src,reads⟩ := WriterArtifactExamples.captured
  have reached := ((Privacy.reaches_submission ..).mp delivery.gates).1
  obtain ⟨x,called,_,yes⟩ := DeploymentIntent.before_key src.checked reached
  obtain ⟨bs,seen,hash⟩ := reads _ yes
  simp only [observed,Option.any_eq_true,decide_eq_true_eq]
  exact ⟨x,called,bs,seen,(CallBudget.signing reached).2.2.2.1,src.copied,(src.read _ called).trans hash⟩

private theorem matching (store : WriterArtifact.Snapshot) (j : Nat)
    (d : BrowserSubmission.Delivery BrowserExample.context) (same : d.sent.req = key.2) :
    inspect [spec] [projectFile] world store key ticket (Event.send (p := people) j (.browser d)) =
      some (observed store d && ImageReceipt.verify [spec] [projectFile] world store d ticket) := by
  exact ite_eq_left (show people.verification j = people.verification key.1 ∧ d.sent.req = key.2 from
    ⟨rfl,same⟩)

theorem alias (j : Nat) :
    inspect [spec] [projectFile] world snapshot key ticket (sent j) = some true := by
  rw [sent,matching snapshot j delivery rfl,localImage,pass,Bool.and_true]

theorem excluded :
    inspect [spec] [projectFile] world snapshot key ticket unrelated = none := by
  have different : ¬ (people.verification 0 = people.verification key.1 ∧
      (EscrowBrowser.delivery .deposit).sent.req = key.2) := by
    intro pair
    have eq : (accepted .deposit).val = (accepted .fill).val := pair.2
    cases EscrowBrowser.samePhase (r := .deposit) (q := .fill)
      (congrArg (CanonicalRequest.signed SignedExample.sha) eq)
  exact ite_eq_right different

theorem conflict :
    inspect [spec] [projectFile] world snapshot key ticket mismatch = some false := by
  have wrong : ImageReceipt.verify [spec] [projectFile] world snapshot
      (EscrowBrowser.delivery .fill) ticket = false := by decide +kernel
  rw [mismatch,matching snapshot 1 _ rfl,wrong,Bool.and_false]

def accepts (store : WriterArtifact.Snapshot) (log : List (Event people)) :=
  ImageInspection.ticket [spec] [projectFile] world store env log key

private theorem evaluate (store : WriterArtifact.Snapshot) (log : List (Event people)) :
    accepts store log =
      let results := log.filterMap (inspect [spec] [projectFile] world store key ticket)
      aligned store env.users ticket && !results.isEmpty && results.all id := by
  have read : WriterBody.restore env.users key.1 key.2 = some ticket := restored
  have root := pinned
  rw [ImagePrediction.check,restored,Option.any_some] at root
  rw [accepts,ImageInspection.ticket,read,Option.any_some]
  simp only [root,Bool.true_and]

theorem acceptedSend (j : Nat) :
    accepts snapshot [sent j] = true ∧ accepts snapshot [unrelated,sent j] = true := by
  simp only [evaluate,List.filterMap_cons_some (alias j),List.filterMap_cons_none excluded,
    List.filterMap_nil]
  exact ⟨rfl,rfl⟩

theorem noRelease :
    accepts snapshot [] = false ∧ accepts snapshot [unrelated] = false := by
  simp only [evaluate,List.filterMap_cons_none excluded,List.filterMap_nil]
  exact ⟨rfl,rfl⟩

theorem rejectsConflict (before after : List (Event people)) :
    accepts snapshot (before ++ mismatch :: after) = false := by
  rw [evaluate]
  apply Bool.and_eq_false_iff.mpr
  right
  apply Bool.eq_false_iff.mpr
  intro ok
  have hit : mismatch ∈ before ++ mismatch :: after := List.mem_append_right _ List.mem_cons_self
  have impossible : id false = true :=
    List.all_eq_true.mp ok false (List.mem_filterMap.mpr ⟨_,hit,conflict⟩)
  contradiction

theorem posted : SourceReplay.requests funded.ledger history = [key] :=
  rfl

theorem checked : check [spec] [projectFile] world snapshot env funded.ledger history = true := by
  rw [check,posted,List.all_cons,List.all_nil,Bool.and_true]
  exact (acceptedSend 0).1

theorem inspected :
    ImageJournal.inspected [spec] [projectFile] world snapshot env funded.ledger history :=
  ImageInspection.verified checked

theorem lateMismatch :
    check [spec] [projectFile] world snapshot env funded.ledger
      (history ++ [.observe mismatch]) = false := by
  have keys : SourceReplay.requests funded.ledger (history ++ [.observe mismatch]) = [key] := rfl
  rw [check,keys,List.all_cons,List.all_nil,Bool.and_true]
  exact rejectsConflict [sent 0] []

def missing : WriterArtifact.Snapshot := {snapshot with read := fun _ => none}
def stale : WriterArtifact.Snapshot :=
  {snapshot with deployments := [{record with code := BrowserExample.code}]}

private theorem denied (store : WriterArtifact.Snapshot) (failed : observed store delivery = false) :
    accepts store [sent 0] = false := by
  have bad : inspect [spec] [projectFile] world store key ticket (sent 0) = some false := by
    rw [sent,matching store 0 delivery rfl,failed,Bool.false_and]
  simp only [evaluate,List.filterMap_cons_some bad,List.filterMap_nil,List.all_cons,
    id_eq,Bool.false_and,Bool.and_false]

theorem unavailable :
    accepts missing [sent 0] = false ∧ accepts stale [sent 0] = false := by
  constructor
  · apply denied
    rw [observed]
    cases DeploymentIntent.invoke missing.deployments missing.contracts delivery.prep
        (DetachedSigning.Projection.digest BrowserExample.context.blake) <;> rfl
  · apply denied
    rw [observed,DeploymentIntent.invoke]
    split <;> rfl

theorem reviewed :
    (ImageReview.packets env.users funded.ledger history).all
      (ImageReview.check [spec] [projectFile] world snapshot) = true ∧
    (ImageReview.packets env.users funded.ledger (history ++ [.observe mismatch])).all
      (ImageReview.check [spec] [projectFile] world snapshot) = false := by
  rw [ImageReview.all,ImageReview.all]
  exact ⟨checked,lateMismatch⟩

theorem withheld (j : Nat) :
    ImageReview.packet env.users [unrelated,sent j] key =
      ImageReview.packet env.users [sent 0] key := by
  apply ImageReview.stable ⟨rfl,fun _ _ => rfl⟩
  have skip : ImageReview.extract key unrelated = none := by
    have no := excluded
    unfold inspect at no
    unfold ImageReview.extract
    simp only [unrelated] at no ⊢
    split at no <;> simp_all
  have emit (i : Nat) : ImageReview.extract key (sent i) = some (ImageReview.disclose delivery) := by
    exact ite_eq_left (show people.verification i = people.verification key.1 ∧
      delivery.sent.req = key.2 from ⟨rfl,rfl⟩)
  rw [List.filterMap_cons_none skip,List.filterMap_cons_some (emit j),
    List.filterMap_cons_some (emit 0)]

end SoraSwap.ImageInspectionExamples
