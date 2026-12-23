/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Flow
import SoraSwap.CodeC10Header

/-! Connect the C10 header, the exact little-endian instruction section,
and the two directions of the asset reachability check. Static paths
may include branches whose data guards cannot hold simultaneously. -/
namespace SoraSwap.CodeC10Image
export CodeImage (File Root Routes header text subjects)
open CodeC10Flow (Valid Run Possible Safe walk)
open CodeFlow (label fetch services need within)
open CodeC10Control (instruction)

def layout (f : File) :=
  f.raw >>> (8 * f.size) == 0 && f.size == f.offset + (text f).size * 4 &&
    CodeC10Header.fits (header f) f.size && CodeC10Header.mode (header f) == 0

def roots (f : File) (labels : Nat) (rs : List Root) :=
  rs.map (fun r => (r.method,r.address)) == CodeC10Header.entries (header f) &&
    rs.all fun r => r.address % 4 == 0 && r.address / 4 < (text f).size &&
      within (label labels (r.address / 4)) r.mask

def found (f : File) (r : Root) (rs : Routes) : Bool :=
  subjects.all fun id => !within (need id) r.mask ||
    rs.any fun w => w.1 == id && walk (text f) id (r.address / 4) w.2

def evidence (f : File) : List Root → List Routes → Bool
  | [],[] => true
  | r::rs,w::ws => found f r w && evidence f rs ws
  | _,_ => false

structure Complete (f : File) (r : Root) : Prop where
  embedded : (r.method,r.address) ∈ CodeC10Header.entries (header f)
  aligned : r.address % 4 = 0
  live : r.address / 4 < (text f).size
  paths : ∀ id ∈ subjects,
    Possible (text f) (r.address / 4) id ↔ within (need id) r.mask = true
  execution : ∀ s, Run (text f) (r.address / 4) s →
    s.pc < (text f).size ∧ (∀ i ∈ s.stack, i < (text f).size) ∧
      ∀ id, instruction (text f) s.pc = .host id → within (need id) r.mask

structure Certified (f : File) (rs : List Root) : Prop where
  valid : layout f
  directory : CodeC10Header.decode (header f) = some (rs.map fun r => (r.method,r.address))
  all : ∀ r ∈ rs, Complete f r
  flow : ∃ labels, Valid (text f) labels

variable {f : File} {r : Root} {rs : List Root} {ws : List Routes} {pc id : Nat}

theorem lower (h : evidence f rs ws) (mem : r ∈ rs) :
    ∀ id ∈ subjects, within (need id) r.mask → Possible (text f) (r.address / 4) id := by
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
        exact ⟨path,go⟩
      · exact ih h.2 more

theorem certify (labels depth : Nat) (ws : List Routes)
    (valid : layout f) (fixed : roots f labels rs)
    (words : CodeC10Flow.check (text f) labels depth)
    (witness : evidence f rs ws) : Certified f rs := by
  have flow := CodeC10Flow.checked words
  have bounds := valid
  simp only [layout,Bool.and_eq_true] at bounds
  have decoded := (CodeC10Header.checked (CodeC10Header.extent bounds.1.2).1).1
  simp only [roots,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at fixed
  refine ⟨valid,decoded.trans (congrArg some fixed.1.symm),?_,⟨labels,flow⟩⟩
  intro r mem
  obtain ⟨⟨align,live⟩,mask⟩ := fixed.2 r mem
  have start : Safe (text f) labels r.mask (r.address / 4) := ⟨live,mask⟩
  refine ⟨fixed.1 ▸ List.mem_map_of_mem mem,align,live,fun id hit =>
    ⟨fun path => CodeFlow.trans (CodeC10Flow.bounded flow live path) mask,
      lower witness mem id hit⟩,?_⟩
  intro s run
  have safe := CodeC10Flow.stack flow start run
  exact ⟨safe.1.1,fun i hit => (safe.2 i hit).1,fun _ => CodeC10Flow.allowed flow start run⟩

def raw (f : File) (pc : Nat) := CodeHeader.part f.raw (f.offset + pc * 4) 4

theorem canonical (ok : Certified f rs) (live : pc < (text f).size) :
    ∃ i, CodeC10Word.decode (raw f pc) = some i ∧ CodeC10Word.encode i = raw f pc ∧
      instruction (text f) pc = CodeC10Control.project pc i := by
  obtain ⟨_,flow⟩ := ok.flow
  rw [raw,← CodeImage.fetch_eq]
  exact CodeC10Control.decoded (flow.word pc live)

theorem restricted (ok : Certified f rs) (live : pc < (text f).size)
    (host : CodeC10Word.decode (raw f pc) = some (.syscall id)) :
    id ∈ services ∧ id ∉ CodeDispatch.excluded ∧ raw f pc = 0x60000000 + id := by
  obtain ⟨_,flow⟩ := ok.flow
  rw [raw,← CodeImage.fetch_eq] at host ⊢
  exact CodeC10Flow.restricted flow live (CodeC10Control.syscalls.mpr host)

end SoraSwap.CodeC10Image
