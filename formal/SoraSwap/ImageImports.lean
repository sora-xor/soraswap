/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ImageEvidence
import SoraSwap.AssetAccess

/-!
The public inventory includes imported views. Validate each substituted
plan in the callee's own contract, following configured addresses from
the actual parent. Two instances of one file can have different children.
-/
namespace SoraSwap.ImageImports
open ComparedImages (Image Report Reach)
open ImageCatalog (Spec Catalog)
open ImageEvidence (Instance Snapshot Bound Accepted)
open AssetAccess (Entry Plan Imported)

structure Port where
  owner : String
  method : String
  deriving DecidableEq

def Port.name (f : Port) := f.owner ++ "." ++ f.method

def routes (layout : ImageCatalog.Plan) (ports : List Port) (parent : Spec) : Plan → Bool
  | .none | .write _ => true
  | .both l r => routes layout ports parent l && routes layout ports parent r
  | .via target sub =>
    layout.any fun child => decide (child.name ∈ parent.targets) &&
      (ports.any fun f => decide (f.name = target ∧ f.owner = child.name)) &&
        routes layout ports child sub

def inspect (layout : ImageCatalog.Plan) (ports : List Port) : List Port → List Entry → Bool
  | [], [] => true
  | f :: fs, e :: es =>
    decide (f.name = e.name) &&
      (layout.any fun s => decide (s.name = f.owner) && routes layout ports s e.plan) &&
        inspect layout ports fs es
  | _, _ => false

def check (layout : ImageCatalog.Plan) (ports : List Port) (entries : List Entry) :=
  inspect layout ports ports entries

variable {layout : ImageCatalog.Plan} {files : List Image} {reports : List Report}
  {x : Snapshot} {ports fs : List Port} {entries : List Entry}
  {p : Plan} {parent : Spec} {target : String} {a : Instance} {image : Image}

theorem inspected (ok : inspect layout ports fs entries = true) :
    fs.map Port.name = entries.map Entry.name ∧
    ∀ e ∈ entries, ∃ f ∈ fs, f.name = e.name ∧ ∃ s ∈ layout, s.name = f.owner ∧
      routes layout ports s e.plan = true := by
  induction fs generalizing entries with
  | nil => cases entries <;> first | contradiction | simp
  | cons f fs ih =>
    cases entries with
    | nil => contradiction
    | cons e es =>
      simp only [inspect,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at ok
      obtain ⟨⟨name,owner⟩,rest⟩ := ok
      obtain ⟨names,more⟩ := ih rest
      refine ⟨by simp only [List.map_cons,name,names],?_⟩
      intro u hit
      rcases List.mem_cons.mp hit with rfl|later
      · exact ⟨f,List.mem_cons_self,name,owner⟩
      obtain ⟨g,member,info⟩ := more _ later
      exact ⟨g,List.mem_cons_of_mem _ member,info⟩

inductive Route (layout : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (x : Snapshot) : Instance → Image → Instance → Image → Prop where
  | here {a s image} : Bound layout files x a s image → Route layout files reports x a image a image
  | step {a s image b t child z last r} :
    Bound layout files x a s image → Bound layout files x b t child →
    b.contract ∈ s.targets → x.imported a.address b.contract = some b.address →
    r ∈ reports → r.root = image → child ∈ r.imports →
    Route layout files reports x b child z last → Route layout files reports x a image z last

theorem Route.reaches {b : Instance} {last : Image}
    (route : Route layout files reports x a image b last) : Reach reports image last := by
  suffices ∀ base, Reach reports base image → Reach reports base last from this image .here
  induction route with
  | here => exact fun _ r => r
  | step _ _ _ _ mem root used _ ih =>
    intro base previous
    exact ih base (.step (root.symm ▸ previous) mem used)

def Target (layout : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (x : Snapshot) (ports : List Port) (a : Instance) (image : Image) (target : String) :=
  ∃ f ∈ ports, f.name = target ∧ ∃ b t last, Bound layout files x b t last ∧
    b.contract = f.owner ∧ Route layout files reports x a image b last ∧ Reach reports image last

theorem traverse (catalog : Catalog layout files reports) (seen : Accepted layout files x)
    (edge : Imported p target) (ok : routes layout ports parent p = true)
    (initial : Bound layout files x a parent image) :
    Target layout files reports x ports a image target := by
  induction edge generalizing parent a image with
  | left _ ih => exact ih (Bool.and_eq_true_iff.mp ok).1 initial
  | right _ ih => exact ih (Bool.and_eq_true_iff.mp ok).2 initial
  | direct =>
    simp only [routes,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨child,mem,⟨via,f,hit,name,owner⟩,_⟩ := ok
    obtain ⟨b,t,last,bound,key,read,r,member,root,linked⟩ := seen.imported catalog initial via
    have route : Route layout files reports x a image b last :=
      .step initial bound (key.symm ▸ via) (by rw [key]; exact read) member root linked (.here bound)
    exact ⟨f,hit,name,b,t,last,bound,key.trans owner.symm,route,route.reaches⟩
  | nested _ ih =>
    simp only [routes,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨child,mem,⟨via,_⟩,sub⟩ := ok
    obtain ⟨b,t,next,bound,key,read,r,member,root,linked⟩ := seen.imported catalog initial via
    have eq := catalog.byName bound.spec mem (bound.key.trans key)
    subst t
    obtain ⟨f,hit,name,z,u,last,found,owner,tail,_⟩ := ih sub bound
    have route : Route layout files reports x a image z last :=
      .step initial bound (key.symm ▸ via) (by rw [key]; exact read) member root linked tail
    exact ⟨f,hit,name,z,u,last,found,owner,route,route.reaches⟩

def Checked (layout : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (entries : List Entry) :=
  ports.map Port.name = entries.map Entry.name ∧
    ∀ x, ImageEvidence.check layout files x = true →
    ∀ e ∈ entries, ∃ f ∈ ports, f.name = e.name ∧
      (∃ a ∈ x.rows, a.contract = f.owner) ∧
      ∀ a ∈ x.rows, a.contract = f.owner →
        ∃ s image, Bound layout files x a s image ∧
          ∀ target, Imported e.plan target → Target layout files reports x ports a image target

theorem verified (catalog : Catalog layout files reports) (ok : check layout ports entries = true) :
    Checked layout files reports ports entries := by
  obtain ⟨names,each⟩ := inspected ok
  refine ⟨names,?_⟩
  intro x pass e hit
  have seen := ImageEvidence.check_iff.mp pass
  obtain ⟨f,mem,name,s,found,owner,paths⟩ := each e hit
  refine ⟨f,mem,name,by rw [← owner]; exact seen.complete _ found,?_⟩
  intro a row key
  obtain ⟨t,file,bound,_⟩ := seen.each _ row
  have same := catalog.byName bound.spec found (bound.key.trans (key.trans owner.symm))
  subst t
  exact ⟨s,file,bound,fun _ edge => traverse catalog seen edge paths bound⟩

end SoraSwap.ImageImports
