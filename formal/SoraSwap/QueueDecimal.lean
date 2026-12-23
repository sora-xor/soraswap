/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FeeDecimal

/-! The queue may use a memoized sum only while all partial sums fit
even at scale 28. Above that threshold, replay the actual charges in
entrypoint hash order before appending the candidate amount. -/
namespace SoraSwap.QueueDecimal

open FeeDecimal (Fits fits fits_iff)
open AssetNumber (parts magnitude)

set_option exponentiation.threshold 512

def bits (m : Nat) := if m = 0 then 0 else m.log2 + 1

def narrow (v : Nat) :=
  fits v && (parts (magnitude v)).any fun (m,d) =>
    decide (bits m.toNat + 4 * (28 - d) < 512)

def Small (v : Nat) := v < 2^511

def add (v w : Nat) := if fits (v + w) then some (v + w) else none

def scan (acc : Nat) (xs : List Nat) := xs.foldlM add acc

def Prefixes (acc : Nat) (xs : List Nat) :=
  ∀ before after, xs = before ++ after → Fits (acc + before.sum)

variable {v q acc y : Nat} {xs : List Nat}

theorem bound (m : Nat) : m < 2^(bits m) := by
  by_cases z : m = 0
  · simp [bits,z]
  · simpa [bits,z] using Nat.lt_log2_self (n := m)

theorem conservative (ok : narrow v) : Small v := by
  obtain ⟨fit,criterion⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨m,d,read,_,_,eq,_⟩ := AssetNumber.quantity_exact (beq_iff_eq.mp fit)
  simp [read] at criterion
  unfold Small
  calc
    v = m * 10^(28-d) := eq
    _ < 2^(bits m) * 10^(28-d) := Nat.mul_lt_mul_of_pos_right (bound m) (Nat.pow_pos (by decide))
    _ ≤ 2^(bits m) * (2^4)^(28-d) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 2^(bits m + 4 * (28-d)) := by rw [Nat.pow_add,Nat.pow_mul]
    _ ≤ 2^511 := Nat.pow_le_pow_right (by decide) (by omega)

theorem smaller (size : Small v) (le : q ≤ v) : Small q :=
  Nat.lt_of_le_of_lt le size

theorem representable (ok : Small v) : Fits v := by
  simpa [FeeDecimal.tick] using FeeDecimal.at_scale (d := 28) (by decide) ok

theorem zero : Fits 0 :=
  representable (Nat.pow_pos (by decide))

theorem plus : add v q = some y ↔ Fits y ∧ y = v + q := by
  simp [add,fits_iff]; grind

theorem cons : Prefixes acc (v :: xs) ↔ Fits acc ∧ Prefixes (acc + v) xs := by
  constructor
  · intro checked
    refine ⟨by simpa using checked [] (v :: xs) rfl,?_⟩
    intro before after h
    simpa [Nat.add_assoc] using checked (v :: before) after (by simp [h])
  · rintro ⟨fit,h⟩ before after eq
    cases before with
    | nil => simpa
    | cons y ys =>
      obtain ⟨rfl,tail⟩ := List.cons.inj eq
      simpa [Nat.add_assoc] using h ys after tail

theorem first (h : Prefixes acc xs) : Fits acc :=
  by simpa using h [] xs rfl

theorem exact (fit : Fits acc) :
    scan acc xs = some y ↔ Prefixes acc xs ∧ y = acc + xs.sum := by
  induction xs generalizing acc with
  | nil => simp [scan,Prefixes,fit,eq_comm]
  | cons x xs ih =>
    change (add acc x).bind (fun n => scan n xs) = some y ↔ _
    rw [Option.bind_eq_some_iff,cons]
    constructor
    · rintro ⟨mid,step,tail⟩
      obtain ⟨size,rfl⟩ := plus.mp step
      obtain ⟨rest,eq⟩ := (ih size).mp tail
      exact ⟨⟨fit,rest⟩,by simpa [Nat.add_assoc] using eq⟩
    · rintro ⟨⟨_,rest⟩,eq⟩
      exact ⟨_,plus.mpr ⟨first rest,rfl⟩,
        (ih (first rest)).mpr ⟨rest,by simpa [Nat.add_assoc] using eq⟩⟩

theorem safe (ok : Small xs.sum) : Prefixes 0 xs := by
  rintro left right rfl
  rw [List.sum_append] at ok
  exact representable (smaller ok (by omega))

theorem append : scan 0 (xs ++ [v]) = (scan 0 xs).bind (fun n => add n v) := by
  simp [scan,List.foldlM_append,Option.bind_eq_bind]

end SoraSwap.QueueDecimal
