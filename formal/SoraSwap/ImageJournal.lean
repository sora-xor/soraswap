/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ImageReceipt
import SoraSwap.ImageMethods
import SoraSwap.ImageData

/-!
For each request in the committed log, use one invocation, one ticket
and its earliest release for all the ledger, target and signing claims.
The extra deployment and file checks apply to that release.
-/
namespace SoraSwap.ImageJournal
open ImageCatalog (Catalog Plan)
open ImageEvidence (Snapshot)
open ImageImports (Port)
open ImageData (Capture snapshot)
open ComparedImages (Image Report)
open SourceBatch (Inputs)
open SourceReplay (requests)
open SourcePrivate (isolate)
open SignerTimeline (Population)
open MultiSigner (Step ledger)
open PostedHistory (batch posted)
open SharedSafety (Secure Earliest)
open AssetPath (Rule)
open ImageReceipt (Released verify)

variable {n : Nat} {p : Population} {plan : Plan} {files : List Image} {reports : List Report}
  {ports : List Port} {x : Snapshot} {env : Inputs n} {store : WriterArtifact.Snapshot}
  {s : Ledger.State n} {xs : List (Step p n)}

def inspected (plan : Plan) (files : List Image) (x : Snapshot)
    (store : WriterArtifact.Snapshot) (env : Inputs n)
    (s : Ledger.State n) (xs : List (Step p n)) :=
  ∀ key ∈ requests s xs, ImagePrediction.check x env key.1 key.2 = true ∧
    ∀ l call tail z req j d, xs = l ++ .invoke call :: tail →
      Ledger.run call.inv.auth (ledger s l) call.inv.ops = some z → call.inv.ops ≠ [] →
      call.tag = some (key.1,req) → req.val = key.2 → Earliest l key.1 req j d →
      WriterArtifact.capture store d ∧
      ∀ t, WriterBody.restore env.users key.1 key.2 = some t →
        WriterArtifact.aligned store env.users t ∧ verify plan files x store d t = true

def Receipt (plan : Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (x : Snapshot) (store : WriterArtifact.Snapshot) (env : Inputs n)
    (xs l : List (Step p n)) (call : MultiSigner.Call n) (tail : List (Step p n))
    (z : Ledger.State n) (k : Nat) (req : CanonicalRequest.Accepted) :=
  Secure xs l tail z k req ∧
    (∀ f w asset, SourceStatement.one (isolate env f) w asset (k,req.val) =
      some (SourceStatement.project w asset call.inv.ops)) ∧
    ∃ t rule a spec file j d choice image, Earliest l k req j d ∧
      call.inv.entry.name = rule.entry.name ∧
      ImagePrediction.Result plan files reports x env k req.val call.inv.ops t rule a spec file ∧
      ImageMethods.Selected plan files reports ports x t a file rule.entry ∧
      Released (p := p) x store env k req t a file j d choice image

def At (plan : Plan) (files : List Image) (reports : List Report) (ports : List Port)
    (entries : List AssetAccess.Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (x : Snapshot) :=
  ∀ {n : Nat} {p : Population} (store : WriterArtifact.Snapshot)
    (env : Inputs n) (s : Ledger.State n) (xs : List (Step p n)),
    env.model.entries = entries → env.model.table = table → env.model.functions = fs →
    env.resolve.storage.imported = x.imported →
    SourceAudit.reconstruct env (requests s xs) = some (posted s xs) →
    (∀ k, p.fields k = BodyCodec.decode) → inspected plan files x store env s xs →
    ∀ l call tail z k req, xs = l ++ .invoke call :: tail →
      Ledger.run call.inv.auth (ledger s l) call.inv.ops = some z → call.inv.ops ≠ [] →
      call.tag = some (k,req) → Secure xs l tail z k req →
      Receipt plan files reports ports x store env xs l call tail z k req

def Checked (plan : Plan) (files : List Image) (reports : List Report) (ports : List Port)
    (entries : List AssetAccess.Entry) (table : List Rule) (fs : List AssetBinding.Function) :=
  ∀ x, ImageEvidence.check plan files x = true → At plan files reports ports entries table fs x

theorem verified {entries : List AssetAccess.Entry} {table : List Rule}
    {fs : List AssetBinding.Function} (c : Catalog plan files reports)
    (methods : ImageMethods.Checked plan files reports ports entries)
    (proof : ImagePrediction.Checked plan files reports entries table fs) :
    Checked plan files reports ports entries table fs := by
  intro x snapshot n p store env s xs bundle routes functions imports full codec checked
    l call tail z k req cut paid active tag safe
  obtain ⟨j,d,first⟩ := safe.first
  have present : batch call ∈ posted s xs := by
    rw [PostedHistory.occurrence cut paid active]
    exact List.mem_append_right _ List.mem_cons_self
  have label : (batch call).tag = some (k,req.val) := by simp [batch,tag]
  obtain ⟨predicted,name⟩ := ImageReceipt.recover full _ present (k,req.val) label
  have hit : (k,req.val) ∈ requests s xs := List.mem_filterMap.mpr ⟨_,present,label⟩
  obtain ⟨root,checks⟩ := checked (k,req.val) hit
  obtain ⟨captured,localCheck⟩ := checks l call tail z req j d cut paid active tag rfl first
  obtain ⟨t,r,a,spec,file,verified⟩ :=
    proof x env bundle routes functions snapshot imports k req.val call.inv.ops predicted root
  obtain ⟨directory,passed⟩ := localCheck t verified.source.parsed.restored
  obtain ⟨choice,image,release⟩ := ImageReceipt.released c (ImageEvidence.check_iff.mp snapshot)
    verified first.1 (codec j) captured directory passed
  refine ⟨safe,?_,t,r,a,spec,file,j,d,choice,image,first,
    (name t verified.source.parsed.restored).trans verified.source.parsed.name.symm,
    verified,methods.select c bundle snapshot verified,release⟩
  intro f w asset
  have same := SourceScope.calculate_eq env (f (k,req.val))
    (show (k,req.val) ∈ [(k,req.val)] from List.mem_cons_self)
  rw [SourceStatement.one,isolate,← same]
  simp [SourceAudit.calculate,verified.source.parsed.restored,predicted,batch]

theorem specialize {entries : List AssetAccess.Entry} {table : List Rule}
    {fs : List AssetBinding.Function} {c : Capture}
    (journal : Checked plan files reports ports entries table fs)
    (accepted : ImageData.Verified plan files c) :
    At plan files reports ports entries table fs (snapshot c) :=
  journal _ (ImageEvidence.check_iff.mpr accepted.accepted)

end SoraSwap.ImageJournal
