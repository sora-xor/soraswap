/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Literals
import SoraSwap.CodeDigest

/-! Parse the complete C10 literal directory from the supplied file.
A scalar is exactly eight bytes. A pointer stores a seven-byte TLV
prefix and a marked digest over exactly the declared payload. -/
namespace SoraSwap.CodeC10Pointers
open CodeImage (File)
open CodeC10Literals (Within base count first stop start finish kind data size payload scalar)
open CodeC10Header (part)
open CodeDigest (low)
open NoritoChecksum (little Bytes)
open PayloadHash (signing digest Conforms)

def slice (f : File) (pos width : Nat) := low width (f.raw >>> (8*pos))

def declared (f : File) (i : Nat) :=
  (part f.raw (start f i + 3) 1 <<< 24) + (part f.raw (start f i + 4) 1 <<< 16) +
    (part f.raw (start f i + 5) 1 <<< 8) + part f.raw (start f i + 6) 1

def stored (f : File) (i : Nat) := slice f (finish f i - 32) 32

def pointer (f : File) (i : Nat) :=
  kind f i == 0 && start f i + 39 ≤ finish f i &&
    part f.raw (start f i + 2) 1 == 1 && declared f i == size f i &&
    stored f i == signing (slice f (data f i) (size f i))

def row (f : File) (i : Nat) :=
  first f ≤ start f i && start f i < finish f i && finish f i ≤ stop f &&
    (if kind f i = 1 then finish f i == start f i + 8 else pointer f i)

def check (f : File) :=
  0 < count f && count f ≤ 65536 && 48 ≤ first f && start f 0 == first f &&
    stop f ≤ f.offset && f.offset ≤ f.size && f.size ≤ 48 + 1048576 &&
    (List.range (count f)).all (row f)

structure Pointer (f : File) (i : Nat) : Prop where
  descriptor : kind f i = 0
  version : part f.raw (start f i + 2) 1 = 1
  length : declared f i = size f i
  extent : data f i + size f i + 32 = finish f i
  bytes : slice f (data f i) (size f i) = payload f i
  checksum : stored f i = signing (payload f i)

structure Table (f : File) : Prop where
  entries : 0 < count f ∧ count f ≤ 65536
  origin : 48 ≤ first f ∧ start f 0 = first f
  limit : f.size ≤ 48 + 1048576
  bounded : ∀ i, i < count f → Within f i
  values : ∀ i, i < count f →
    (kind f i = 1 ∧ scalar f i = some (part f.raw (start f i) 8)) ∨ Pointer f i

variable {f : File} {i j : Nat}

theorem bytes (f : File) (pos width : Nat) :
    slice f pos width = little width (part f.raw pos width) := by
  rw [slice,part,← CodeDigest.low_eq,CodeDigest.clip]

theorem cut (f : File) (p a b : Nat) :
    slice f p (a + b) = slice f p a ++ slice f (p+a) b := by
  simp only [slice,CodeDigest.cut,Nat.shiftRight_add,Nat.mul_add]

theorem fileSlice {pos width : Nat} (fits : pos+width ≤ f.size) :
    ((little f.size f.raw).drop pos).take width = slice f pos width := by
  have decompose := cut f 0 pos (width + (f.size - (pos+width)))
  rw [show pos + (width + (f.size - (pos+width))) = f.size by omega] at decompose
  have image : slice f 0 f.size = little f.size f.raw := by simp [slice,CodeDigest.low_eq]
  have len (a b : Nat) : (slice f a b).length = b := by rw [bytes,NoritoChecksum.length]
  rw [← image,decompose,Nat.zero_add,cut f pos width]
  rw [List.drop_left' (len 0 pos),List.take_left' (len pos width)]

theorem pointer_ok (h : pointer f i = true) : Pointer f i := by
  simp only [pointer,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨k,width⟩,version⟩,len⟩,hash⟩ := h
  have eq : slice f (data f i) (size f i) = payload f i := bytes _ _ _
  exact ⟨k,version,len,by unfold data size; omega,eq,by rw [hash,eq]⟩

theorem verified (layout : CodeC10Image.layout f = true) (ok : check f = true) : Table f := by
  simp only [check,row,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨n,bound⟩,lo⟩,head⟩,a⟩,b⟩,limit⟩,rows⟩ := ok
  have inside : ∀ i, i < count f → Within f i := fun i lt =>
    ⟨layout,lt,(rows i lt).1.1.1,(rows i lt).1.1.2,(rows i lt).1.2,a,b⟩
  refine ⟨⟨n,bound⟩,⟨lo,head⟩,limit,inside,fun i lt => ?_⟩
  have h := (rows i lt).2
  split at h
  · rename_i k
    exact .inl ⟨k,ite_eq_left ⟨inside i lt,k,beq_iff_eq.mp h⟩⟩
  · exact .inr (pointer_ok h)

theorem Table.pointerAt (h : Table f) (lt : i < count f) (tag : kind f i = 0) :
    Pointer f i := by
  rcases h.values i lt with ⟨bad,_⟩ | ok
  · omega
  · exact ok

theorem Table.adjacent (h : Table f) (more : i+1 < count f) :
    start f i < finish f i ∧ finish f i = start f (i+1) := by
  exact ⟨(h.bounded i (by omega)).2.2.2.1,ite_eq_right (by omega)⟩

theorem Table.disjoint (h : Table f) (before : i < j) (live : j < count f) :
    finish f i ≤ start f j := by
  induction j with
  | zero => omega
  | succ j ih =>
    obtain ⟨gt,eq⟩ := h.adjacent live
    by_cases same : i = j
    · rw [same,eq]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega) (by omega)) (by omega)

theorem Table.frame (h : Table f) (lt : i < count f) (p : Pointer f i) :
    ((little f.size f.raw).drop (start f i)).take (finish f i - start f i) =
      slice f (start f i) 7 ++ payload f i ++ signing (payload f i) := by
  obtain ⟨_,_,_,_,a,b,c⟩ := h.bounded i lt
  have bound := p.extent
  unfold data at bound
  rw [fileSlice (by omega),show finish f i - start f i = 7 + size f i + 32 by omega,cut,cut]
  rw [show start f i + (7 + size f i) = finish f i - 32 by omega]
  change slice f (start f i) 7 ++ slice f (data f i) (size f i) ++ stored f i = _
  rw [p.checksum,p.bytes]

theorem Table.integrity (h : Table f) (lt : i < count f) (p : Pointer f i) :
    ∃ front b, Conforms (payload f i) (front ++ [b]) ∧ front.length = 31 ∧
      stored f i = front ++ [b ||| 1] ∧ (b ||| 1).toNat % 2 = 1 := by
  obtain ⟨_,_,_,_,a,b,c⟩ := h.bounded i lt
  have cap := h.limit
  obtain ⟨front,last,n,raw,marked,odd⟩ := PayloadHash.marked (payload f i)
  refine ⟨front,last,(PayloadHash.exact _ _).mpr ⟨?_,raw⟩,n,p.checksum.trans marked,odd⟩
  rw [payload,NoritoChecksum.length]
  unfold size
  omega

end SoraSwap.CodeC10Pointers
