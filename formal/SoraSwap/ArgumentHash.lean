/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Blake3Chunk
import SoraSwap.SigningKeys

/-! Unkeyed 32-byte BLAKE3 for the compact argument string in
tools/contract_deploy/src/call_intent.rs. Separate tree construction
from evaluation so that the leaf counters and root domain are explicit. -/
namespace SoraSwap.ArgumentHash

open Blake3Block (CV Step compress initial encode)
open Blake3Shape (Bytes Tree Valid plan chunks)
open Blake3Chunk (chunk Chain)

def parentFlags (root : Bool) := if root then 12 else 4

def parent (root : Bool) (l r : CV) :=
  compress initial (encode l ++ encode r) 0 64 (parentFlags root)

def eval : Bool → Tree → CV
  | root, .leaf i xs => chunk i root xs
  | root, .node l r => parent root (eval false l) (eval false r)

def digest (xs : Bytes) := encode (eval true (plan 0 xs))

def hex (bs : Bytes) := String.ofList (SigningKeys.digits false bs)
def text (xs : Bytes) := hex (digest xs)

/-- The relation records leaf compressions with the global chunk count
and parent compressions with counter zero and a full block of children. -/
inductive Trace : Bool → Tree → CV → Prop
  | leaf {i : Nat} {xs : Bytes} {root : Bool} {v : CV} (fits : i < 2^64)
      (blocks : Chain i root true initial xs v) : Trace root (.leaf i xs) v
  | node {root : Bool} {l r : Tree} {a b v : CV}
      (left : Trace false l a) (right : Trace false r b)
      (step : Step initial (encode a ++ encode b) 0 64 (parentFlags root) v) :
      Trace root (.node l r) v

variable {xs ys : Bytes} {root : Bool} {tree : Tree} {v : CV} {s : String}

theorem full (a b : CV) : (encode a ++ encode b).length = 64 := by
  rw [List.length_append,Blake3Block.length,Blake3Block.length]

theorem trace (ok : ∀ p ∈ chunks tree, p.1 < 2^64) :
    Trace root tree (eval root tree) := by
  induction tree generalizing root with
  | leaf i xs => exact .leaf (ok _ List.mem_cons_self) (Blake3Chunk.correct.mpr rfl)
  | node l r il ir =>
    rw [chunks,List.forall_mem_append] at ok
    exact .node (il ok.1) (ir ok.2)
      ((Blake3Block.step (Nat.le_of_eq (full _ _)) _ _ _ _ _).mpr rfl)

theorem Trace.value (run : Trace root tree v) : eval root tree = v := by
  induction run with
  | leaf limit blocks => exact Blake3Chunk.correct.mp blocks
  | node left right step il ir =>
    rw [eval,il,ir]
    exact (Blake3Block.step (Nat.le_of_eq (full _ _)) _ _ _ _ _).mp step

def Conforms (xs bytes : Bytes) :=
  xs.length < 2^64 ∧ ∃ tree v, Valid 0 xs tree ∧ Trace true tree v ∧ encode v = bytes

theorem exact : Conforms xs ys ↔ xs.length < 2^64 ∧ digest xs = ys := by
  constructor
  · rintro ⟨limit,tree,v,h,ok,rfl⟩
    exact ⟨limit,by rw [digest,Blake3Shape.unique.mp h,ok.value]⟩
  · rintro ⟨limit,rfl⟩
    have shape : Valid 0 xs (plan 0 xs) := Blake3Shape.unique.mpr rfl
    refine ⟨limit,_,_,shape,trace ?_,rfl⟩
    rintro ⟨i,part⟩ mem
    exact shape.bound (by unfold Blake3Shape.before; omega) mem

theorem length (xs : Bytes) : (digest xs).length = 32 :=
  Blake3Block.length _

theorem hex_injective (eq : hex xs = hex ys) : xs = ys := by
  have digits := congrArg String.toList eq
  simp only [hex,String.toList_ofList] at digits
  apply Option.some.inj
  rw [← (SigningKeys.decode_digits false xs).1,digits,(SigningKeys.decode_digits false ys).1]

theorem text_iff : text xs = text ys ↔ digest xs = digest ys :=
  ⟨hex_injective,congrArg hex⟩

theorem text_length (xs : Bytes) : (text xs).toList.length = 64 := by
  rw [text,hex,String.toList_ofList,(SigningKeys.decode_digits false _).2,length]

theorem text_conforms : xs.length < 2^64 ∧ text xs = s ↔
    ∃ bytes, Conforms xs bytes ∧ hex bytes = s := by
  simp only [exact]
  constructor
  · rintro ⟨size,rfl⟩
    exact ⟨_,⟨size,rfl⟩,rfl⟩
  · rintro ⟨_,⟨size,rfl⟩,rfl⟩
    exact ⟨size,rfl⟩

end SoraSwap.ArgumentHash
