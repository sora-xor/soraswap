/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ImageData
import SoraSwap.CodeC10Header
import SoraSwap.CanonicalRequest

/-!
The production C10 profile has a 48-byte fixed header followed by CNTR.
Byte 6 selects ordinary execution, bytes 7 through 14 are the zero trace
bound, byte 15 is the ABI version and bytes 16 through 47 identify the ABI.
Match this prefix against each complete local file, independently of the
observed replies. The rest of the artifact stays opaque in the catalog.
-/
namespace SoraSwap.ImageHeader
open ComparedImages (Image)
open ImageData (Capture snapshot)
open ImageCatalog (Plan)
open ImageEvidence (Bound Instance Snapshot)

def abi := "53704f53d8ca5eef21077f3f678b89dcd3d248a7ad25eb5e33514743dcd72ca5"

def preamble (hash : String) := "49564d00010100000000000000000001" ++ hash ++ "434e5452"

/-- The same prefix as a little-endian integer for the C10 reader. -/
def production : CodeC10Header.Header :=
  ⟨52,0x010000000000000000000101004d5649 + (CodeC10Header.abi <<< 128) + (0x52544e43 <<< 384)⟩

theorem current :
    production.raw >>> (8 * production.size) = 0 ∧
    CodeC10Header.fixed production = true ∧ CodeC10Header.mode production = 0 ∧
    CodeC10Header.cycles production = 0 ∧ CodeC10Header.part production.raw 48 4 = 0x52544e43 ∧
    (preamble abi).toList = (CanonicalRequest.hex
      (CodeC10Header.octets production.size production.raw)).map (fun b => Char.ofNat b.toNat) := by
  decide +kernel

def Fits (image : Image) := ∃ body : String, image.hex = preamble abi ++ body

def Reviewed (files : List Image) := ∀ image ∈ files, Fits image

theorem reviewed {files : List Image} (bodies : List String)
    (whole : files.map Image.hex = bodies.map (preamble abi ++ ·)) : Reviewed files := by
  intro image mem
  have loaded : image.hex ∈ bodies.map (preamble abi ++ ·) := whole ▸ List.mem_map_of_mem mem
  obtain ⟨body,_,eq⟩ := List.mem_map.mp loaded
  exact ⟨body,eq.symm⟩

def check (x : Snapshot) := x.rows.all fun a => a.code.abiHash == abi

structure Verified (plan : Plan) (files : List Image) (c : Capture) : Prop where
  evidence : ImageData.Verified plan files c
  headers : Reviewed files
  advertised : ∀ a ∈ (snapshot c).rows, a.code.abiHash = abi

variable {plan : Plan} {files : List Image} {c : Capture}

theorem verify (evidence : ImageData.Verified plan files c)
    (headers : Reviewed files) (labels : check (snapshot c) = true) :
    Verified plan files c := by
  refine ⟨evidence,headers,?_⟩
  simpa only [check,List.all_eq_true,beq_iff_eq] using labels

theorem Verified.matchesHeader (h : Verified plan files c)
    {a : Instance} {s : ImageCatalog.Spec} {file : Image}
    (actual : Bound plan files (snapshot c) a s file) :
    a.code.abiHash = abi ∧ ∃ body, file.hex = preamble a.code.abiHash ++ body ∧
      (snapshot c).bytes a.space a.code.codeHash =
        some ⟨c.network,a.space,a.code.codeHash,file.hex⟩ := by
  obtain ⟨body,full⟩ := h.headers file actual.file
  have label := h.advertised a actual.row
  exact ⟨label,body,by rw [label]; exact full,actual.bytes⟩

end SoraSwap.ImageHeader
