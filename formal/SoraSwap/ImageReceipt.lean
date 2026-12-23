/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ImagePrediction
import SoraSwap.WriterArtifact
import SoraSwap.SourceProtection

/-!
A successful application or native replay provides the original ordered
batches. Recover the prediction for each tagged batch without inspecting
the approval book a second time. Match the earliest signed browser
preparation to a local file and to the independent artifact observation.
-/
namespace SoraSwap.ImageReceipt
open ImageCatalog (Catalog Spec Plan)
open ImageEvidence (Instance Snapshot)
open ComparedImages (Image Report)
open SourceBatch (Inputs predict)
open SourceAudit (reconstruct calculate)
open AssetIntent (Ticket)
open AssetPath (Rule)
open BrowserSubmission (Delivery)
open CanonicalRequest (Accepted Bytes)
open SignerTimeline (Population)
open PostedHistory (Batch)
open WriterArtifact (compare compared)
open SignedCalls (Context)

variable {n : Nat} {env : Inputs n} {ks : SourceScope.Keys} {bs : List (Batch n)}
  {plan : Plan} {files : List Image} {reports : List Report} {x : Snapshot}
  {a : Instance} {s : Spec} {file : Image} {store : WriterArtifact.Snapshot}
  {p : Population} {j k : Nat} {req : Accepted} {r : Rule} {t : Ticket}
  {ops : List (Ledger.Op n)} {d : Delivery (p.context j)}

theorem recover (ok : reconstruct env ks = some bs) :
    ∀ b ∈ bs, ∀ key, b.tag = some key → predict env key.1 key.2 = some b.ops ∧
      ∀ t, WriterBody.restore env.users key.1 key.2 = some t → b.name = t.signature.root := by
  unfold reconstruct at ok
  induction ks generalizing bs with
  | nil => cases ok; simp
  | cons key rest ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨b,now,others⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,later,result⟩ := Option.bind_eq_some_iff.mp others
    cases result
    intro batch mem tag same
    rcases List.mem_cons.mp mem with rfl|hit
    · obtain ⟨ticket,read,next⟩ := Option.bind_eq_some_iff.mp now
      obtain ⟨items,price,h⟩ := Option.bind_eq_some_iff.mp next
      cases h
      cases same
      refine ⟨price,?_⟩
      intro t restored
      have eq : ticket = t := Option.some.inj (read.symm.trans restored)
      subst t
      rfl
    exact ih later _ hit _ same

def verify {c : Context} (plan : Plan) (files : List Image) (x : Snapshot)
    (store : WriterArtifact.Snapshot) (d : Delivery c) (t : Ticket) :=
  x.rows.any fun a => decide (a.address = t.address ∧ a.code = d.prep.stable.code) &&
    plan.any fun s => decide (s.name = t.contract) &&
      files.any fun file => decide (file.path = s.path) &&
        compare store d.prep.raw.scope.requestedEnv t d.prep.stable.code file

structure Released (x : Snapshot) (store : WriterArtifact.Snapshot) (env : Inputs n)
    (k : Nat) (req : Accepted) (t : Ticket) (a : Instance) (file : Image)
    (j : Nat) (d : Delivery (p.context j)) (choice : DeploymentIntent.Choice) (image : Bytes) : Prop where
  signed : WriterKey.Signed (p := p) env.users k req (WriterBody.input t) j d
  selection : WriterArtifact.Match store d t choice image
  localFile : compared store choice image file
  sameCode : a.code = d.prep.stable.code
  hash : CallArtifact.literal image = a.code.codeHash
  literal : x.bytes a.space a.code.codeHash =
    some ⟨x.network,a.space,a.code.codeHash,ArgumentHash.hex image⟩

theorem released (catalog : Catalog plan files reports)
    (snapshot : ImageEvidence.Accepted plan files x)
    (valid : ImagePrediction.Result plan files reports x env k req.val ops t r a s file)
    (release : SharedSafety.Released p k req j d) (codec : p.fields j = BodyCodec.decode)
    (source : WriterArtifact.capture store d) (directory : WriterArtifact.aligned store env.users t)
    (pass : verify plan files x store d t = true) :
    ∃ choice bytes, Released (p := p) x store env k req t a file j d choice bytes := by
  obtain ⟨signed,choice,image,selection⟩ :=
    WriterArtifact.released valid.source.parsed release codec source directory
  simp only [verify,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨b,mem,⟨address,code⟩,u,spec,name,other,loaded,path,agrees⟩ := pass
  have h := valid.origin
  have same := snapshot.identifies mem h.bound.row (address.trans h.target.symm)
  subst b
  have contract := catalog.byName spec h.bound.spec (name.trans (h.bound.key.trans h.owner).symm)
  subst u
  have sameFile := catalog.byPath loaded h.bound.file (path.trans h.bound.path.symm)
  subst other
  have obs := selection.selection.comparison.mp agrees
  refine ⟨choice,image,signed,selection,obs,code,?_,?_⟩
  · rw [code]; exact selection.selection.digest
  rw [obs.2]
  exact h.bound.bytes

end SoraSwap.ImageReceipt
