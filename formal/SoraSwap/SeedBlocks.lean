/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SeedEcho

/-! For a known 32-byte seed, three windows of ten complete Base64
triples suffice to check arbitrary enclosing messages. Their encodings
are independent of the surrounding bytes. -/
namespace SoraSwap.SeedBlocks
open Privacy (Bytes)
open SigningBoundary (Seed)
open SeedEcho.Projection (base64)
open SignatureEncoding (emit)

def blocks (k : Seed) : List Bytes :=
  [0,1,2].map fun i => base64 ((k.val.drop i).take 30)

theorem append {x y : Bytes} (aligned : x.length % 3 = 0) :
    base64 (x ++ y) = base64 x ++ base64 y := by
  suffices emit (x ++ y) = emit x ++ emit y by
    simp only [base64,SignatureEncoding.encode,String.toList_ofList,this,List.map_append]
  induction x using emit.induct with
  | case1 => rfl
  | case2 x => contradiction
  | case3 x y => contradiction
  | case4 a b c rest ih =>
    have h : rest.length % 3 = 0 := by simp only [List.length_cons] at aligned; omega
    simp only [List.cons_append,emit,ih h]

private theorem size (k : Seed) {i : Nat} (h : i ∈ [0,1,2]) :
    ((k.val.drop i).take 30).length = 30 := by
  simp only [List.length_take,List.length_drop,k.property]
  simp at h
  omega

variable {k : Seed} {b raw : Bytes}

theorem width (h : b ∈ blocks k) : b.length = 40 := by
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp h
  simp only [base64,List.length_map,String.length_toList,
    (SignatureEncoding.shape _).1,size k mem]

private theorem digit (i : Nat) : (61 : UInt8) ≠ (SignatureEncoding.digit i).toNat.toUInt8 := by
  by_cases small : i < 63
  · exact (show ∀ j : Fin 63, (61 : UInt8) ≠ (SignatureEncoding.digit j.val).toNat.toUInt8 by
      decide +kernel) ⟨i,small⟩
  · simp only [SignatureEncoding.digit,ite_eq_right (by omega : ¬ i < 26),
      ite_eq_right (by omega : ¬ i < 52),ite_eq_right (by omega : ¬ i < 62),
      ite_eq_right (by omega : i ≠ 62)]
    decide

private theorem noPad {x : Bytes} (aligned : x.length % 3 = 0) :
    (61 : UInt8) ∉ base64 x := by
  unfold base64 SignatureEncoding.encode
  rw [String.toList_ofList]
  induction x using emit.induct with
  | case1 => simp [emit]
  | case2 _ | case3 _ _ => contradiction
  | case4 a b c rest ih =>
    have h : rest.length % 3 = 0 := by simp only [List.length_cons] at aligned; omega
    simp [emit,digit,ih h]

theorem unpadded (h : b ∈ blocks k) : (61 : UInt8) ∉ b := by
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp h
  exact noPad (by rw [size k mem])

theorem embedded (inside : List.IsInfix k.val raw) :
    ∃ b ∈ blocks k, List.IsInfix b (base64 raw) := by
  obtain ⟨left,right,rfl⟩ := inside
  have aligned : ∃ i ∈ ([0,1,2] : List Nat), (left.length + i) % 3 = 0 := by
    by_cases a : left.length % 3 = 0
    · exact ⟨0,by simp,a⟩
    by_cases b : left.length % 3 = 1
    · exact ⟨2,by simp,by omega⟩
    · exact ⟨1,by simp,by omega⟩
  obtain ⟨i,mem,align⟩ := aligned
  refine ⟨_,List.mem_map.mpr ⟨i,mem,rfl⟩,?_⟩
  have start : (left ++ k.val.take i).length % 3 = 0 := by
    simp only [List.length_append,List.length_take,k.property]
    simp at mem
    omega
  have stop : ((k.val.drop i).take 30).length % 3 = 0 := by rw [size k mem]
  refine ⟨base64 (left ++ k.val.take i),base64 ((k.val.drop i).drop 30 ++ right),?_⟩
  rw [List.append_assoc,← append stop,← append start]
  simp only [← List.append_assoc,List.take_append_drop]
  rw [List.append_assoc left,List.take_append_drop]

end SoraSwap.SeedBlocks
