/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ImageJournal

/-!
A reviewer can retain the submitted signer and address, public image
catalog and import resolution, and the request-specific calculation
inputs. The receipt still identifies the same signed release and file.
-/
namespace SoraSwap.ImagePrivate
open ImageCatalog (Plan)
open ImageEvidence (Snapshot)
open ImageImports (Port)
open ImageJournal (Receipt)
open ImageReceipt (Released)
open ComparedImages (Image Report)
open SourcePrivate (isolate)
open SourceScope (restrict Defaults)
open SourceBatch (Inputs)
open SignerTimeline (Population)
open MultiSigner (Step Call)
open CanonicalRequest (Accepted)

variable {n : Nat} {p : Population} {plan : Plan} {files : List Image}
  {reports : List Report} {ports : List Port} {x : Snapshot} {store : WriterArtifact.Snapshot}
  {env : Inputs n} {xs l tail : List (Step p n)} {call : Call n}
  {z : Ledger.State n} {k : Nat} {req : Accepted}

def Hidden (env localEnv : Inputs n) (k : Nat) (req : Accepted) :=
  (∀ j, j ≠ k → (localEnv.users j).account = "" ∧ ∀ addr, (localEnv.users j).resolve addr = none) ∧
  (∀ addr, SourceDirectory.address req.val ≠ some addr → (localEnv.users k).resolve addr = none) ∧
  (∀ t, (t.key,t.request) ≠ (k,req.val) →
    localEnv.model.word t = [] ∧ localEnv.tick t = none) ∧
  ∀ t addr i, (t.key,t.request) ≠ (k,req.val) ∨ addr ≠ t.address ∨
      (env.model.word t).length ≤ i →
    (∀ key, localEnv.resolve.storage.observed t addr key i = none) ∧
    ∀ name key, localEnv.resolve.storage.amountAt t addr name key i = none

theorem hidden (f : RequestBook.Ticket → Defaults n) :
    Hidden env (isolate env f (k,req.val)) k req := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j other
    simp [isolate,restrict,SourceDirectory.directory,Ne.symm other]
  · intro addr other
    apply SourceDirectory.withheld
    intro q used
    cases List.mem_singleton.mp used
    exact other
  · intro t other
    have absent : ¬ SourceScope.selected [(k,req.val)] t :=
      fun h => other (List.mem_singleton.mp h)
    simp [isolate,restrict,absent]
  · intro t addr i off
    apply SourceScope.hidden
    simpa only [SourceScope.selected,List.mem_singleton] using off

def Checked (plan : Plan) (files : List Image) (reports : List Report) (ports : List Port)
    (entries : List AssetAccess.Entry) (table : List AssetPath.Rule)
    (fs : List AssetBinding.Function) :=
  ∀ {n : Nat} {p : Population} (x : Snapshot) (store : WriterArtifact.Snapshot)
    (env : Inputs n) (xs l : List (Step p n)) (call : Call n) (tail : List (Step p n))
    (z : Ledger.State n) (k : Nat) (req : Accepted),
    env.model.entries = entries → env.model.table = table → env.model.functions = fs →
    ImageEvidence.check plan files x = true → env.resolve.storage.imported = x.imported →
    (∀ j, p.fields j = BodyCodec.decode) →
    Receipt plan files reports ports x store env xs l call tail z k req →
    ∃ t rule a spec file j d choice bytes,
      SharedSafety.Earliest l k req j d ∧
      ImagePrediction.Result plan files reports x env k req.val call.inv.ops t rule a spec file ∧
      ImageMethods.Selected plan files reports ports x t a file rule.entry ∧
      Released (p := p) x store env k req t a file j d choice bytes ∧
      ∀ f, let localEnv := isolate env f (k,req.val)
           Hidden env localEnv k req ∧
           ImagePrediction.Result plan files reports x localEnv k req.val call.inv.ops t rule a spec file ∧
           Released (p := p) x store localEnv k req t a file j d choice bytes

theorem verified {entries : List AssetAccess.Entry} {table : List AssetPath.Rule}
    {fs : List AssetBinding.Function} (c : ImageCatalog.Catalog plan files reports)
    (proof : ImagePrediction.Checked plan files reports entries table fs) :
    Checked plan files reports ports entries table fs := by
  intro n p x store env xs l call tail z k req bundle routes functions pass imports codec receipt
  obtain ⟨_,_,t,r,a,s,file,j,d,choice,bytes,first,_,result,method,signed⟩ := receipt
  refine ⟨t,r,a,s,file,j,d,choice,bytes,first,result,method,signed,?_⟩
  intro f localEnv
  have used : (k,req.val) ∈ [(k,req.val)] := List.mem_cons_self
  have read : WriterBody.restore localEnv.users k req.val = some t :=
    (SourceDirectory.same (SourceDirectory.retains env.users used)).symm.trans result.source.parsed.restored
  have computed : SourceBatch.predict localEnv k req.val = some call.inv.ops :=
    (SourceScope.predict_eq env (f (k,req.val)) used).symm.trans
      (SourceValidity.iff_parsed.mpr ⟨t,r,result.source.parsed⟩)
  have start : ImagePrediction.check x localEnv k req.val = true := by
    rw [ImagePrediction.check,read,Option.any_some,ImagePrediction.root]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨result.origin.network,result.origin.label⟩,
      List.any_eq_true.mpr ⟨a,result.origin.bound.row,
        decide_eq_true ⟨result.origin.target,result.origin.owner⟩⟩⟩
  obtain ⟨u,r',a',s',file',localResult⟩ :=
    proof x localEnv bundle routes functions pass imports k req.val call.inv.ops computed start
  have ticket : u = t := Option.some.inj (localResult.source.parsed.restored.symm.trans read)
  subst u
  have rule : r' = r := result.source.onlyRule _ localResult.source.parsed.found
    localResult.source.parsed.name
  subst r'
  obtain ⟨rfl,rfl,rfl⟩ :=
    result.origin.unique c (ImageEvidence.check_iff.mp pass) localResult.origin
  refine ⟨hidden f,localResult,?_,signed.selection,signed.localFile,signed.sameCode,
    signed.hash,signed.literal⟩
  obtain ⟨input,seen,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp rest
  have decoded : WriterBody.decode localEnv.users k req.val.body = some (WriterBody.input t) := by
    cases last
    exact seen
  exact WriterKey.signedBy decoded first.1 (codec j)

end SoraSwap.ImagePrivate
