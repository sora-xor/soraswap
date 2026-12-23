/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ImageDisclosure

/-!
Derive the per-occurrence receipt, the private statement for each
prefix, and protection over the full history from the same checks.
The proof uses the posted invocation at that exact cut of the list.
-/
namespace SoraSwap.ImageProtection
open ImageCatalog (Plan)
open ImageEvidence (Snapshot)
open ImageImports (Port)
open ImageJournal (Receipt)
open ComparedImages (Image Report)
open Ledger (State)
open SignerTimeline (Population)
open MultiSigner (Step ledger events)
open SourcePrivate (isolate)
open SourceProtection (Protected)
open SourceReplay (requests)
open SourceAudit (fromModel)
open SourceBatch (Inputs Tick)
open PostedHistory (Policy posted)
open SharedSafety (Coherent)
open AssetPath (Site Rule)

structure Result {n : Nat} {p : Population} (plan : Plan) (files : List Image)
    (reports : List Report) (ports : List Port) (x : Snapshot) (store : WriterArtifact.Snapshot)
    (env : Inputs n) (s : State n) (xs : List (Step p n)) : Prop where
  unique : (requests s xs).Nodup
  reviewed : ImageDisclosure.Complete plan files x store env.users s xs
  prefixes : ∀ l r, xs = l ++ r → ∀ f, Protected (isolate env f) s xs l
  each : ∀ l call tail z, xs = l ++ .invoke call :: tail →
    Ledger.run call.inv.auth (ledger s l) call.inv.ops = some z → call.inv.ops ≠ [] →
    ∃ k req, call.tag = some (k,req) ∧
      Receipt plan files reports ports x store env xs l call tail z k req

def At (plan : Plan) (files : List Image) (reports : List Report) (ports : List Port)
    (entries : List AssetAccess.Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (x : Snapshot) :=
  ∀ {n : Nat} {p : Population} (store : WriterArtifact.Snapshot)
    (d : Policy n) (word : AssetIntent.Ticket → List Site)
    (pool : AssetIntent.Ticket → SwapIntent.Venue n)
    (hub : AssetIntent.Ticket → N3xIntent.Snapshot n)
    (ticks : AssetIntent.Ticket → Option (Tick n)) (s : State n) (xs : List (Step p n)),
    let env := fromModel d ⟨entries,table,fs,word,pool,hub⟩ ticks
    d.approvals.all (AssetAlignment.review d.network d.users AssetSignatures.all d.resolve table fs word) = true →
    d.approvals.all (SwapIntent.review d.network d.users AssetSignatures.all d.resolve pool) = true →
    d.approvals.all (N3xIntent.review d.network d.users AssetSignatures.all d.resolve hub) = true →
    (posted s xs).all (HookEvidence.check d ticks) = true →
    Coherent (events xs) →
    SharedSafety.accept d.users s xs (WriterAudit.permits d) = true →
    (∀ k, p.fields k = BodyCodec.decode) →
    d.resolve.storage.imported = x.imported →
    (ImageDisclosure.batch env.users s xs).all (ImageDisclosure.check plan files x store) = true →
    Result plan files reports ports x store env s xs

def Checked (plan : Plan) (files : List Image) (reports : List Report) (ports : List Port)
    (entries : List AssetAccess.Entry) (table : List Rule) (fs : List AssetBinding.Function) :=
  ∀ x, ImageEvidence.check plan files x = true → At plan files reports ports entries table fs x

variable {plan : Plan} {files : List Image} {reports : List Report} {ports : List Port}
  {entries : List AssetAccess.Entry} {table : List Rule} {fs : List AssetBinding.Function}

theorem verified (source : SourceCertificate.Checked entries table fs)
    (journal : ImageJournal.Checked plan files reports ports entries table fs) :
    Checked plan files reports ports entries table fs := by
  intro x pass n p store d word pool hub ticks s xs env paths swaps hubs hooks directory ok codec
    storage checks
  have full := source d word pool hub ticks s xs paths swaps hubs hooks
    (Bool.and_eq_true_iff.mp ok).2 codec xs [] (List.append_nil _).symm
  have secure := SourceProtection.verified source d word pool hub ticks s xs paths swaps hubs hooks
    directory ok codec
  refine ⟨full.exact.unique,ImageDisclosure.complete codec checks,secure,?_⟩
  intro l call tail z cut paid active
  obtain ⟨k,req,tag,_,_,safe⟩ := SharedSafety.atCall directory ok cut paid active
  exact ⟨k,req,tag,journal x pass store env s xs rfl rfl rfl storage full.exact.exactBatches
    codec (ImageDisclosure.verified (env := env) codec checks) l call tail z k req cut paid active tag safe⟩

theorem observed {c : ImageData.Capture}
    (claim : Checked plan files reports ports entries table fs)
    (verified : ImageData.Verified plan files c) :
    At plan files reports ports entries table fs (ImageData.snapshot c) :=
  claim _ (ImageEvidence.check_iff.mpr verified.accepted)

end SoraSwap.ImageProtection
