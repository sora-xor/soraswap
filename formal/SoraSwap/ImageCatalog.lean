/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ComparedImages

/-!
Give contract keys and import names to the exact image reports. The two
components of each key determine both its qualified name and artifact path.
The byte comparisons are inherited from the same closed report set.
-/
namespace SoraSwap.ImageCatalog
open ComparedImages (Image Report Reach Closed)

structure Key where
  space : String
  contract : String
  deriving DecidableEq

def Key.name (k : Key) := k.space ++ "." ++ k.contract
def Key.path (k : Key) := "artifacts/compiled/" ++ k.space ++ "/" ++ k.contract ++ ".to"

structure Spec where
  key : Key
  imports : List Key
  deriving DecidableEq

def Spec.name (s : Spec) := s.key.name
def Spec.path (s : Spec) := s.key.path
def Spec.edges (s : Spec) := s.imports.map Key.path
def Spec.targets (s : Spec) := s.imports.map Key.name

abbrev Plan := List Spec

def check (plan : Plan) :=
  decide ((plan.map Spec.name).Nodup ∧ (plan.map Spec.path).Nodup) &&
    plan.all fun s => decide (s.targets.Nodup) &&
      s.imports.all fun k => plan.any fun t => decide (t.key = k)

structure Catalog (plan : Plan) (files : List Image) (reports : List Report) : Prop where
  closed : Closed files (plan.map Spec.edges) reports
  names : (plan.map Spec.name).Nodup
  paths : (plan.map Spec.path).Nodup
  loaded : files.map Image.path = plan.map Spec.path
  targets : ∀ s ∈ plan, s.targets.Nodup ∧ ∀ k ∈ s.imports, ∃ t ∈ plan, t.key = k

variable {plan : Plan} {files : List Image} {reports : List Report} {s t : Spec}
  {image other : Image}

theorem certify (checked : check plan = true)
    (loaded : files.map Image.path = plan.map Spec.path)
    (closed : Closed files (plan.map Spec.edges) reports) : Catalog plan files reports := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true] at checked
  exact ⟨closed,checked.1.1,checked.1.2,loaded,checked.2⟩

theorem unique {α β : Type} {f : α → β} {xs : List α} {x y : α}
    (nd : (xs.map f).Nodup) (a : x ∈ xs) (b : y ∈ xs) (eq : f x = f y) : x = y := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp a with rfl | ina <;> rcases List.mem_cons.mp b with rfl | inb
    · rfl
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨_,inb,eq.symm⟩))
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨_,ina,eq⟩))
    exact ih nd.2 ina inb

theorem Catalog.byName (c : Catalog plan files reports)
    (a : s ∈ plan) (b : t ∈ plan) (same : s.name = t.name) : s = t :=
  unique c.names a b same

theorem Catalog.byPath (c : Catalog plan files reports)
    (a : image ∈ files) (b : other ∈ files) (same : image.path = other.path) : image = other :=
  unique (c.loaded.symm ▸ c.paths : (files.map Image.path).Nodup) a b same

theorem Catalog.file (c : Catalog plan files reports) (hit : s ∈ plan) :
    ∃ file ∈ files, file.path = s.path := by
  apply List.mem_map.mp
  rw [c.loaded]
  exact List.mem_map_of_mem hit

private theorem pair {α β γ δ : Type} {xs : List α} {ys : List β}
    {f : α → γ} {g : β → γ} {u : α → δ} {v : β → δ}
    (left : xs.map f = ys.map g) (right : xs.map u = ys.map v) :
    ∀ y ∈ ys, ∃ x ∈ xs, f x = g y ∧ u x = v y := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at left
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at left right
      intro t hit
      rcases List.mem_cons.mp hit with rfl|h
      · exact ⟨x,List.mem_cons_self,left.1,right.1⟩
      obtain ⟨z,mem,result⟩ := ih left.2 right.2 t h
      exact ⟨z,List.mem_cons_of_mem _ mem,result⟩

theorem Catalog.report (c : Catalog plan files reports) (hit : s ∈ plan)
    (loaded : image ∈ files) (path : image.path = s.path) :
    ∃ r ∈ reports, r.root = image ∧ r.imports.map Image.path = s.edges := by
  have roots : reports.map (fun r => r.root.path) = plan.map Spec.path := by
    rw [← c.loaded,← c.closed.1,List.map_map]; rfl
  obtain ⟨r,seen,eq,edges⟩ := pair roots c.closed.2.1 s hit
  have member : r.root ∈ files := by rw [← c.closed.1]; exact List.mem_map_of_mem seen
  exact ⟨r,seen,c.byPath member loaded (eq.trans path.symm),edges⟩

theorem Catalog.nested (c : Catalog plan files reports) (hit : s ∈ plan)
    (loaded : image ∈ files) (path : image.path = s.path)
    (edge : t.name ∈ s.targets) (target : t ∈ plan)
    (member : other ∈ files) (child : other.path = t.path) :
    ∃ r ∈ reports, r.root = image ∧ other ∈ r.imports := by
  obtain ⟨k,ik,named⟩ := List.mem_map.mp edge
  obtain ⟨u,inside,uk⟩ := (c.targets _ hit).2 _ ik
  have eq : u = t := c.byName inside target (by rw [Spec.name,uk]; exact named)
  subst u
  obtain ⟨r,present,root,deps⟩ := c.report hit loaded path
  have listed : other.path ∈ r.imports.map Image.path := by
    rw [deps,child,Spec.path,uk]; exact List.mem_map_of_mem ik
  obtain ⟨actual,used,matchPath⟩ := List.mem_map.mp listed
  have linked : Reach reports image actual := .step (root.symm ▸ .here) present used
  have same := c.byPath (c.closed.2.2 _ loaded _ linked).2.1 member matchPath
  exact ⟨r,present,root,same ▸ used⟩

end SoraSwap.ImageCatalog
