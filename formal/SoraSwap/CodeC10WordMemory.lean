/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10FrameReturn

/-! The ordinary C10 guest uses wrapping effective addresses and an aligned
eight-byte access. The range endpoint must still fit in a u64. Read every
operand before updating a destination, even when it aliases its base. -/
namespace SoraSwap.CodeC10WordMemory
open CodeC10BytePC (Word)
open CodeC10ControlStep (Bank read)
open CodeC10Region (Memory Region Store EqualOn memory inside)

def put (b : Bank) (reg : Nat) (v : Word) : Bank :=
  fun i => if i = reg ∧ reg ≠ 0 then v else b i

def effective (b : Bank) (base : Nat) (disp : Int) :=
  (read b base + BitVec.ofInt 64 disp).toNat

def window (a : Nat) : Region := ⟨a,a+8⟩
def valid (a : Nat) : Bool := a % 8 == 0 && a+8 < 2^64

def bytes (m : Memory) (a : Nat) : List UInt8 :=
  (List.range 8).map fun i => ⟨m (a+i)⟩

def load (m : Memory) (a : Nat) := BitVec.ofNat 64 (NoritoChecksum.read (bytes m a))

def store (a : Nat) (v : Word) : Store :=
  ⟨window a,fun i => ((NoritoChecksum.little 8 v.toNat)[i]?.getD 0).toBitVec⟩

def applyStore (m : Memory) (w : Store) := memory m [w]

def deposit (b : Bank) (r base : Nat) (disp : Int) :=
  store (effective b base disp) (read b r)

def restore (m : Memory) (b : Bank) (r base : Nat) (disp : Int) :=
  put b r (load m (effective b base disp))

variable {a i j r base : Nat} {m n : Memory} {v : Word} {b : Bank} {disp : Int}

theorem after (b : Bank) (r i : Nat) (v : Word) :
    read (put b r v) i = if i = 0 then 0 else if i = r then v else read b i := by
  simp only [CodeC10ControlStep.read,put]
  by_cases z : i = 0
  · simp [z]
  by_cases h : i = r
  · subst r; simp [z]
  simp [h,z]

theorem address (b : Bank) (base : Nat) (disp : Int) :
    effective b base disp = ((((read b base).toNat : Int) + disp) % (2^64)).toNat := by
  unfold effective
  rw [BitVec.toNat_add,BitVec.toNat_ofInt]
  omega

theorem byteIndex (h : i < 8) (m : Memory) (a : Nat) :
    (bytes m a)[i]? = some ⟨m (a+i)⟩ := by
  rw [List.getElem?_eq_getElem (by simp [bytes,h])]
  simp only [bytes,List.getElem_map,List.getElem_range]

theorem placed (m : Memory) (a : Nat) (v : Word) :
    bytes (applyStore m (store a v)) a = NoritoChecksum.little 8 v.toNat := by
  apply List.ext_getElem
  · simp [bytes,NoritoChecksum.length]
  intro i hi hv
  have lt : i < 8 := by simpa [bytes] using hi
  have hit : inside (window a) (a+i) := by simp [inside,window,lt]
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hi,byteIndex lt]
  simp only [applyStore,memory,store,hit,↓reduceIte,show (window a).start = a from rfl,Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hv,Option.getD_some]

theorem roundtrip (m : Memory) (a : Nat) (v : Word) :
    load (applyStore m (store a v)) a = v := by
  rw [load,placed,NoritoChecksum.roundtrip (by exact v.isLt)]
  simp

theorem untouched (w : Store) (h : ¬inside w.range i) :
    applyStore m w i = m i := by
  simp [applyStore,memory,h]

theorem sameLoad (equal : EqualOn (window a) m n) : load m a = load n a := by
  have eq : bytes m a = bytes n a := by
    apply List.map_congr_left
    intro i mem
    have lt := List.mem_range.mp mem
    rw [equal (a+i) (by simp [inside,window,lt])]
  rw [load,load,eq]

theorem disjoint (l : valid a) (h : valid j) (diff : a ≠ j) :
    load (applyStore m (store a v)) j = load m j := by
  apply sameLoad
  intro i inJ
  apply untouched
  intro inA
  simp only [valid,inside,store,window,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at *
  have h₁ := of_decide_eq_true inJ.1
  have h₂ := of_decide_eq_true inJ.2
  have h₃ := of_decide_eq_true inA.1
  have h₄ := of_decide_eq_true inA.2
  omega

theorem spill {dst : Nat} (nz : dst ≠ 0) (next : Bank) (reg : Nat) (q : Nat) (off : Int)
    (same : effective next q off = effective b base disp) :
    read (restore (applyStore m (deposit b reg base disp)) next dst q off) dst = read b reg := by
  rw [restore,after,deposit,same,roundtrip]
  simp [nz]

end SoraSwap.CodeC10WordMemory
