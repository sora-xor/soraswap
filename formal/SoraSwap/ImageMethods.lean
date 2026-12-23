/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ImagePrediction
import SoraSwap.ImageImports
import SoraSwap.ComparedAssets

/-!
The ports come from the successful bytecode units. The entries and
the owner labels come from separate source projections. Check agreement
before identifying the method selected by a restored ticket.
-/
namespace SoraSwap.ImageMethods
open ComparedImages (Image Report)
open ImageCatalog (Plan Catalog)
open ImageEvidence (Snapshot Instance)
open ImageImports (Port Target)
open AssetAccess (Entry Imported)
open AssetIntent (Ticket)

def agrees (ports : List Port) :=
  ports.all fun f => (AssetBindings.owners.lookup f.name).all (· == f.owner)

structure Checked (plan : Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (entries : List Entry) : Prop where
  imports : ImageImports.Checked plan files reports ports entries
  compared : ComparedAssets.Checked entries (ports.map Port.name)
  distinct : (ports.map Port.name).Nodup
  owner : ∀ f ∈ ports, ∀ name, AssetBindings.owners.lookup f.name = some name → name = f.owner

variable {plan : Plan} {files : List Image} {reports : List Report} {ports : List Port}
  {entries : List Entry} {x : Snapshot} {t : Ticket} {a : Instance} {file : Image}

theorem verified (catalog : Catalog plan files reports)
    (valid : AssetAccess.approved entries = true)
    (paths : ImageImports.check plan ports entries = true)
    (cover : ComparedAssets.covers entries (ports.map Port.name) = true)
    (unique : (ports.map Port.name).Nodup) (labels : agrees ports = true) :
    Checked plan files reports ports entries := by
  refine ⟨ImageImports.verified catalog paths,ComparedAssets.checked valid cover,unique,?_⟩
  intro f mem name owner
  have := List.all_eq_true.mp labels f mem
  simpa [owner] using this

def Selected (plan : Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (x : Snapshot) (t : Ticket) (a : Instance) (file : Image)
    (entry : Entry) :=
  (⟨t.contract,t.method⟩ : Port) ∈ ports ∧
    (∀ f ∈ ports, f.name = entry.name → f = ⟨t.contract,t.method⟩) ∧
    ∀ target, Imported entry.plan target → Target plan files reports x ports a file target

theorem Checked.select {n : Nat} {env : SourceBatch.Inputs n} {k : Nat}
    {q : CanonicalRequest.Request} {ops : List (Ledger.Op n)} {r : AssetPath.Rule}
    {s : ImageCatalog.Spec} (h : Checked plan files reports ports entries)
    (catalog : Catalog plan files reports) (bundle : env.model.entries = entries)
    (pass : ImageEvidence.check plan files x = true)
    (result : ImagePrediction.Result plan files reports x env k q ops t r a s file) :
    Selected plan files reports ports x t a file r.entry := by
  have member : r.entry ∈ entries := bundle ▸ result.source.publicEntry
  obtain ⟨f,mem,named,_,each⟩ := h.imports.2 x pass r.entry member
  have root := named.trans result.source.parsed.name
  have owner := h.owner f mem t.contract (by rw [root]; exact result.origin.label)
  have eq : f = ⟨t.contract,t.method⟩ := by
    have name := root.trans result.source.parsed.valid.name
    cases f with
    | mk c m =>
      change t.contract = c at owner
      subst c
      simp [Port.name,AssetIntent.Ticket.root] at name
      rw [name]
  obtain ⟨u,other,bound,all⟩ := each a result.origin.bound.row (result.origin.owner.trans owner)
  have same := bound.unique catalog (ImageEvidence.check_iff.mp pass) result.origin.bound rfl
  rw [same.2.2] at all
  exact ⟨eq ▸ mem,fun _ hit name =>
    (ImageCatalog.unique h.distinct hit mem (name.trans named.symm)).trans eq,all⟩

end SoraSwap.ImageMethods
