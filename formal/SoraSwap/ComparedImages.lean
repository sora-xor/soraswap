/- SPDX-License-Identifier: Apache-2.0 -/
import Std

/-!
A report carries the full compared image and the files passed to the
linker. The concrete replay checks literal equality on canonical hex,
including metadata. A witness indexes the manifest for each import.
The bytes supplied by the compiler and the filesystem are trusted inputs.
-/
namespace SoraSwap.ComparedImages

structure Image where
  path : String
  hex : String

structure Report where
  root : Image
  imports : List Image

/-- Each step follows an actual import of the previous image. -/
inductive Reach (reports : List Report) (start : Image) : Image → Prop
  | here : Reach reports start start
  | step {prev : Report} {next : Image} :
      Reach reports start prev.root → prev ∈ reports → next ∈ prev.imports →
      Reach reports start next

def Closed (manifest : List Image) (expected : List (List String)) (reports : List Report) :=
  reports.map Report.root = manifest ∧
  reports.map (fun r => r.imports.map Image.path) = expected ∧
  ∀ start ∈ manifest, ∀ target, Reach reports start target →
    (∃ r ∈ reports, r.root = target) ∧ target ∈ manifest ∧
    ∀ file ∈ manifest, file.path = target.path → file = target

private theorem unique {files : List Image} {a b : Image}
    (nd : (files.map Image.path).Nodup)
    (ha : a ∈ files) (hb : b ∈ files) (same : a.path = b.path) : a = b := by
  induction files with
  | nil => contradiction
  | cons file files ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp ha with rfl | ina <;> rcases List.mem_cons.mp hb with rfl | inb
    · rfl
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨_, inb, same.symm⟩))
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨_, ina, same⟩))
    · exact ih nd.2 ina inb

/-- Even an indirect callee uses the unique file whose entire contents
    were also compared as a top-level contract. No hash axiom is needed. -/
theorem closed {manifest : List Image} {expected : List (List String)} {reports : List Report}
    (indices : List Nat)
    (nd : (manifest.map Image.path).Nodup)
    (roots : reports.map Report.root = manifest)
    (edges : reports.map (fun r => r.imports.map Image.path) = expected)
    (imports : (reports.flatMap Report.imports).map some = indices.map (manifest[·]?)) :
    Closed manifest expected reports := by
  refine ⟨roots, edges, ?_⟩
  intro start loaded target reach
  have mem : target ∈ manifest := by
    cases reach with
    | here => exact loaded
    | step _ hr hi =>
      have found := List.mem_map_of_mem (f := some) (List.mem_flatMap.mpr ⟨_, hr, hi⟩)
      rw [imports] at found
      obtain ⟨_, _, eq⟩ := List.mem_map.mp found
      exact List.mem_of_getElem? eq
  refine ⟨List.mem_map.mp ?_, mem, fun _ h => unique nd h mem⟩
  exact roots.symm ▸ mem

end SoraSwap.ComparedImages
