/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFlow
import SoraSwap.CodeHeader

/-!
The raw file is a byte count and one little-endian natural number.
The witness supplies the split, candidate labels and concrete paths.
The checker derives both the public directory and every instruction
from the original file, independently of all candidate paths.
-/
namespace SoraSwap.CodeImage
open CodeFlow

structure File where
  owner : String
  size : Nat
  raw : Nat
  offset : Nat

def header (f : File) : CodeHeader.Header :=
  ⟨f.offset,f.raw % (1 <<< (8 * f.offset))⟩

def text (f : File) : Text :=
  ⟨(f.size - f.offset) / 4, f.raw >>> (8 * f.offset)⟩

def layout (f : File) : Bool :=
  f.raw >>> (8 * f.size) == 0 && f.size == f.offset + (text f).size * 4 && CodeHeader.check (header f)

theorem fetch_eq (f : File) (pc : Nat) :
    fetch (text f) pc = CodeHeader.part f.raw (f.offset + pc * 4) 4 := by
  simp only [fetch,text,CodeHeader.part,Nat.left_distrib,Nat.shiftRight_add]
  rw [show 8 * (pc * 4) = pc * 32 by omega]
  rfl

structure Root where
  method : String
  address : Nat
  mask : Nat

def subjects := [0x2c,0x22,0x23,0x20,0xa9]

abbrev Routes := List (Nat × List Nat)

def found (t : Text) (r : Root) (rs : Routes) : Bool :=
  subjects.all fun id =>
    !within (need id) r.mask ||
      rs.any fun w => w.1 == id && walk t id (r.address / 4) w.2

def roots (f : File) (labels : Nat) (rs : List Root) :=
  rs.map (fun r => (r.method,r.address)) == CodeHeader.entries (header f) &&
    rs.all fun r => r.address % 4 == 0 && r.address / 4 < (text f).size &&
      within (label labels (r.address / 4)) r.mask

def evidence (t : Text) : List Root → List Routes → Bool
  | [], [] => true
  | r :: rs, w :: ws => found t r w && evidence t rs ws
  | _, _ => false

def Complete (f : File) (r : Root) :=
  (r.method,r.address) ∈ CodeHeader.entries (header f) ∧ r.address % 4 = 0 ∧
    r.address / 4 < (text f).size ∧
    (∀ id ∈ subjects, Possible (text f) (r.address / 4) id ↔ within (need id) r.mask = true) ∧
    ∀ s, Run (text f) (r.address / 4) s →
      s.pc < (text f).size ∧
      (∀ saved ∈ s.stack, saved < (text f).size) ∧
      ∀ id, instruction (text f) s.pc = .host id →
        id ∈ services ∧ within (need id) r.mask = true

structure Certified (f : File) (rs : List Root) : Prop where
  valid : layout f = true
  directory : CodeHeader.decode (header f) = some (rs.map (fun r => (r.method,r.address)))
  all : ∀ r ∈ rs, Complete f r
  every : ∀ i, i < (text f).size → admitted (instruction (text f) i) = true

variable {f : File} {t : Text} {r : Root} {rs : List Root}
  {labels depth : Nat} {ws : List Routes}

theorem lower (h : evidence t rs ws = true) (mem : r ∈ rs) :
    ∀ id ∈ subjects, within (need id) r.mask = true → Possible t (r.address / 4) id := by
  induction rs generalizing ws with
  | nil => contradiction
  | cons x xs ih =>
    cases ws with
    | nil => contradiction
    | cons w rest =>
      rw [evidence,Bool.and_eq_true] at h
      rcases List.mem_cons.mp mem with rfl | more
      · intro id hit live
        have a := List.all_eq_true.mp h.1 id hit
        simp only [live,Bool.not_true,Bool.false_or,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at a
        obtain ⟨⟨_,path⟩,_,rfl,go⟩ := a
        exact possible go .here
      · exact ih h.2 more

theorem certify (labels depth : Nat) (ws : List Routes)
    (valid : layout f = true) (fixed : roots f labels rs = true)
    (checkedWords : check (text f) labels depth = true)
    (witness : evidence (text f) rs ws = true) : Certified f rs := by
  simp only [roots,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at fixed
  have right : CodeHeader.check (header f) = true := by
    simp only [layout,Bool.and_eq_true] at valid
    exact valid.2
  have h := CodeHeader.checked right
  refine ⟨valid,h.1.trans (congrArg some fixed.1.symm),?_,
    fun _ live => (checked checkedWords live).1⟩
  intro r mem
  obtain ⟨⟨align,live⟩,cap⟩ := fixed.2 r mem
  have ok : Good (text f) labels r.mask (r.address / 4) := ⟨live,cap⟩
  refine ⟨fixed.1 ▸ List.mem_map_of_mem mem,align,live,fun id hit =>
    ⟨fun p => (bounded checkedWords ok p).2, lower witness mem id hit⟩,?_⟩
  intro s run
  exact ⟨(reached checkedWords ok (stack run).1).1,
    fun i atStack => (reached checkedWords ok ((stack run).2 i atStack)).1,
    fun _ host => (allowed checkedWords ok run host).2⟩

end SoraSwap.CodeImage
