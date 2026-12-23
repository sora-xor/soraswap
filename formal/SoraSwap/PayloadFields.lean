/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CompactField

/-! Untagged fixed-arity records. The caller supplies the arity. Recovery consumes exactly the declared fields and preserves any suffix. -/
namespace SoraSwap.PayloadFields

open NoritoChecksum (Bytes little read)
open CompactField (pack split separated)

def encode (fields : List Bytes) := fields.flatMap pack

def decode : Nat → Bytes → List Bytes × Bytes
  | 0, bs => ([],bs)
  | n+1, bs =>
    let first := split bs
    let rest := decode n first.2
    (first.1 :: rest.1,rest.2)

def readField (bs : Bytes) (i : Nat) :=
  ((decode (i+1) bs).1[i]?).getD []

def Small (fields : List Bytes) := ∀ bs ∈ fields, bs.length < 16384

variable {xs ys : List Bytes} {raw : Bytes} {n : Nat}

theorem roundtrip (ok : Small xs) (tail : Bytes) :
    decode xs.length (encode xs ++ tail) = (xs,tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have next := ih (fun _ h => ok _ (List.mem_cons_of_mem _ h))
    change decode (xs.length+1) ((pack x ++ encode xs) ++ tail) = _
    rw [List.append_assoc,decode,separated (ok x List.mem_cons_self)]
    simp only [next]

theorem recovered (ok : Small xs) : decode xs.length (encode xs) = (xs,[]) := by
  simpa only [List.append_nil] using roundtrip ok []

theorem field (ok : Small xs) {bs : Bytes} (pos : xs[n]? = some bs) :
    readField (encode xs) n = bs := by
  induction xs generalizing n with
  | nil => simp at pos
  | cons x xs ih =>
    have eq : encode (x :: xs) = pack x ++ encode xs := rfl
    rw [readField,eq,decode,separated (ok x List.mem_cons_self)]
    cases n with
    | zero => exact Option.some.inj pos
    | succ n => exact ih (fun _ h => ok _ (List.mem_cons_of_mem _ h)) pos

theorem unique (one : Small xs) (two : Small ys) (arity : xs.length = ys.length) :
    encode xs = encode ys ↔ xs = ys := by
  constructor
  · intro eq
    have h := recovered one
    rw [arity,eq,recovered two] at h
    exact (Prod.mk.inj h).1.symm
  · rintro rfl; rfl

theorem limit (xs : List Bytes) :
    (encode xs).length ≤ xs.length * 2 + (xs.map List.length).sum := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    change (pack x ++ encode xs).length ≤ _
    have le := CompactField.short x
    rw [List.length_append,List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem beneath (bs : Bytes) : bs.length ≤ (pack bs).length := by
  rw [pack,List.length_append]; omega

theorem small (ok : (encode xs).length < 16384) : Small xs := by
  induction xs with
  | nil => simp [Small]
  | cons a xs ih =>
    change (pack a ++ encode xs).length < 16384 at ok
    rw [List.length_append] at ok
    have len := beneath a
    simp only [Small,List.forall_mem_cons]
    exact ⟨by omega,ih (by omega)⟩

theorem vector_small (ok : (CompactField.vector xs).length < 16384) : Small xs := by
  change (little 8 xs.length ++ encode xs).length < 16384 at ok
  rw [List.length_append] at ok
  exact small (by omega)

end SoraSwap.PayloadFields
