/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ImageData

/-!
Run the finite structural checks with short labels. A single substitution
for these labels must reconstruct both the original file list and the
entire observation by definitional equality. Only payloads are substituted.
No injectivity, digest or equality oracle is assumed.
-/
namespace SoraSwap.ImageExpansion
open ImageCatalog (Plan)
open ImageEvidence (Instance Reply)
open ImageData (Capture Verified snapshot)
open ComparedImages (Image)

def image (d : String → String) (f : Image) : Image := {f with hex := d f.hex}
def reply (d : String → String) (r : Reply) : Reply := {r with hex := d r.hex}
def expand (d : String → String) (c : Capture) : Capture :=
  {c with artifacts := c.artifacts.map (reply d)}

variable {plan : Plan} {files short : List Image} {c small : Capture}

theorem read (d : String → String) (small : Capture) (space : Nat) (hash : String) :
    (snapshot (expand d small)).bytes space hash =
      ((snapshot small).bytes space hash).map (reply d) := by
  simp only [snapshot,expand,List.find?_map]
  rfl

theorem verified (d : String → String)
    (h : Verified plan short small) (localFiles : short.map (image d) = files)
    (allReplies : expand d small = c) : Verified plan files c := by
  subst files c
  refine ⟨⟨h.accepted.unique,?_,h.accepted.complete⟩,?_,?_,h.abi,h.links⟩
  · intro a row
    obtain ⟨s,f,bound,links⟩ := h.accepted.each _ row
    refine ⟨s,image d f,⟨row,bound.spec,bound.key,List.mem_map_of_mem bound.file,bound.path,?_⟩,links⟩
    unfold ImageEvidence.recorded
    rw [read,bound.bytes]
    rfl
  · simp only [expand,List.map_map]
    exact h.distinct
  · intro r seen
    obtain ⟨orig,member,rfl⟩ := List.mem_map.mp seen
    exact h.used orig member

end SoraSwap.ImageExpansion
