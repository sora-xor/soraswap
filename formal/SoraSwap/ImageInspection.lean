/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ImageJournal

/-!
A finite sufficient check for the local image premises. Reconstruct
one possible verifier transcript from the recorded verdict and read.
This proves consistency and assumes faithful records. The check covers
all matching sends, including aliases of the same verification key.
-/
namespace SoraSwap.ImageInspection
open ImageCatalog (Plan)
open ImageEvidence (Snapshot)
open ComparedImages (Image)
open SignerTimeline (Population Event)
open MultiSigner (Step events)
open SourceReplay (requests)
open SourceBatch (Inputs)
open AssetIntent (Ticket)
open BrowserSubmission (Delivery)
open SignedCalls (Context)
open DeploymentIntent (invoke)
open DetachedSigning.Projection (digest)

def observed {c : Context} (store : WriterArtifact.Snapshot) (d : Delivery c) :=
  (invoke store.deployments store.contracts d.prep (digest c.blake)).any fun choice =>
    (store.read choice.contract.artifact).any fun image =>
      decide (d.prep.raw.localIntentVerified = true ∧
        d.exchange.code = d.prep.stable.code.codeHash ∧
        d.exchange.artifact = CallArtifact.literal image)

def aligned (store : WriterArtifact.Snapshot) (users : MultiSigner.Directory) (t : Ticket) :=
  store.deployments.all fun r => decide (r.address = t.address →
    (users t.key).resolve t.address = some r.key)

def inspect {p : Population} (plan : Plan) (files : List Image) (x : Snapshot)
    (store : WriterArtifact.Snapshot) (key : RequestBook.Ticket) (t : Ticket) :
    Event p → Option Bool
  | .send j (.browser d) =>
    if p.verification j = p.verification key.1 ∧ d.sent.req = key.2 then
      some (observed store d && ImageReceipt.verify plan files x store d t)
    else none
  | _ => none

def ticket {n : Nat} {p : Population} (plan : Plan) (files : List Image) (x : Snapshot)
    (store : WriterArtifact.Snapshot) (env : Inputs n) (log : List (Event p))
    (key : RequestBook.Ticket) :=
  (WriterBody.restore env.users key.1 key.2).any fun t =>
    let results := log.filterMap (inspect plan files x store key t)
    ImagePrediction.root x t && aligned store env.users t && !results.isEmpty && results.all id

def check {n : Nat} {p : Population} (plan : Plan) (files : List Image) (x : Snapshot)
    (store : WriterArtifact.Snapshot) (env : Inputs n) (s : Ledger.State n) (xs : List (Step p n)) :=
  (requests s xs).all (ticket plan files x store env (events xs))

variable {plan : Plan} {files : List Image} {x : Snapshot} {store : WriterArtifact.Snapshot}
  {n : Nat} {p : Population} {env : Inputs n} {s : Ledger.State n} {xs : List (Step p n)}

theorem captured {c : Context} {d : Delivery c} (h : observed store d = true) :
    WriterArtifact.capture store d := by
  simp only [observed,Option.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨choice,ran,image,read,ok,copied,actual⟩ := h
  let helper := fun path => decide (path = choice.contract.artifact)
  refine ⟨helper,fun _ => CallArtifact.literal image,⟨?_,copied,fun _ _ => actual⟩,?_⟩
  · simp [ok,DeploymentIntent.verdict,ran,helper]
  intro path pass
  have same : path = choice.contract.artifact := of_decide_eq_true pass
  subst path
  exact ⟨image,read,rfl⟩

theorem verified (pass : check plan files x store env s xs = true) :
    ImageJournal.inspected plan files x store env s xs := by
  intro key hit
  have good := List.all_eq_true.mp pass key hit
  simp only [ticket,Option.any_eq_true,Bool.and_eq_true] at good
  obtain ⟨t,read,⟨⟨root,directory⟩,_⟩,ok⟩ := good
  refine ⟨by simp [ImagePrediction.check,read,root],?_⟩
  intro l call tail z req j d split _ _ _ value first
  obtain ⟨left,right,cut,_⟩ := first.2
  have sent : Event.send j (.browser d) ∈ events xs := by
    have subevents : events l ⊆ events xs := by
      rw [split,show events (l ++ .invoke call :: tail) = events l ++ events tail by simp [events]]
      exact List.subset_append_left _ _
    exact subevents (by rw [cut]; exact List.mem_append_right _ List.mem_cons_self)
  have same := first.1.2.1
  have request := first.1.2.2.1.symm.trans value
  have used : (observed store d && ImageReceipt.verify plan files x store d t) = true :=
    List.all_eq_true.mp ok (observed store d && ImageReceipt.verify plan files x store d t)
      (List.mem_filterMap.mpr ⟨_,sent,by simp [inspect,same,request]⟩)
  obtain ⟨seen,checked⟩ := Bool.and_eq_true_iff.mp used
  refine ⟨captured seen,?_⟩
  intro other restored
  obtain rfl : t = other := Option.some.inj (read.symm.trans restored)
  exact ⟨fun r mem => of_decide_eq_true (List.all_eq_true.mp directory r mem),checked⟩

end SoraSwap.ImageInspection
