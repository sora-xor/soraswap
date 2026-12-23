/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.NoritoChecksum

/-! Compact Norito lengths in the range used by the checked writer schemas and numeric records. Projection functions below are left inverses on bounded inputs. -/
namespace SoraSwap.CompactField

open NoritoChecksum (Bytes little read)

def prefixBytes (n : Nat) : Bytes :=
  if n < 128 then [n.toUInt8] else [(128 + n%128).toUInt8,(n/128).toUInt8]

def pack (bs : Bytes) := prefixBytes bs.length ++ bs

def first (bs : Bytes) : Nat × Bytes :=
  let n := (bs.headD 0).toNat
  if n < 128 then (n,bs.drop 1)
  else (n - 128 + (bs[1]?.getD 0).toNat * 128,bs.drop 2)

def split (bs : Bytes) : Bytes × Bytes :=
  let p := first bs
  (p.2.take p.1,p.2.drop p.1)

def vector (xs : List Bytes) :=
  little 8 xs.length ++ xs.flatMap pack

def loop : Nat → Bytes → List Bytes
  | 0, _ => []
  | n+1, bs => (split bs).1 :: loop n (split bs).2

def unpack (bs : Bytes) := loop (read (bs.take 8)) (bs.drop 8)

def Fits (xs : List Bytes) := xs.length < 256^8 ∧ ∀ x ∈ xs, x.length < 16384

variable {n : Nat} {xs ys : Bytes} {parts pieces : List Bytes}

theorem size (n : Nat) : (prefixBytes n).length = if n < 128 then 1 else 2 := by
  unfold prefixBytes
  split <;> simp_all

theorem short (xs : Bytes) : (pack xs).length ≤ 2 + xs.length := by
  rw [pack,List.length_append,size]
  split <;> omega

theorem leading (ok : n < 16384) (tail : Bytes) :
    first (prefixBytes n ++ tail) = (n,tail) := by
  have back (i : Nat) (h : i < 256) : i.toUInt8.toNat = i := Nat.mod_eq_of_lt h
  unfold prefixBytes
  split
  · rename_i small
    change (if n.toUInt8.toNat < 128 then (n.toUInt8.toNat,tail) else _) = _
    rw [back _ (by omega),ite_eq_left small]
  · let a := 128 + n%128
    let b := n/128
    change (if a.toUInt8.toNat < 128 then _ else
      (a.toUInt8.toNat - 128 + b.toUInt8.toNat * 128,tail)) = _
    dsimp only [a,b]
    rw [back _ (by omega),back _ (by omega),ite_eq_right (by omega)]
    congr 1
    omega

theorem separated (ok : xs.length < 16384) (ys : Bytes) :
    split (pack xs ++ ys) = (xs,ys) := by
  rw [split,pack,List.append_assoc,leading ok]
  simp only [List.take_left,List.drop_left]

theorem distinct (a : xs.length < 16384) (b : ys.length < 16384) {s t : Bytes}
    (eq : pack xs ++ s = pack ys ++ t) : xs = ys ∧ s = t := by
  have same := congrArg split eq
  rw [separated a,separated b] at same
  exact Prod.mk.inj same

theorem injective (a : xs.length < 16384) (b : ys.length < 16384) (eq : pack xs = pack ys) :
    xs = ys :=
  (distinct (s := []) (t := []) a b (by rw [eq])).1

theorem sequence (ok : ∀ x ∈ parts, x.length < 16384) :
    loop parts.length (parts.flatMap pack) = parts := by
  induction parts with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.flatMap_cons,loop,separated (ok _ List.mem_cons_self)]
    exact congrArg (List.cons x) (ih (fun _ h => ok _ (List.mem_cons_of_mem _ h)))

theorem restored (ok : Fits parts) : unpack (vector parts) = parts := by
  rw [unpack,vector,List.take_left' (NoritoChecksum.length ..),
    List.drop_left' (NoritoChecksum.length ..),NoritoChecksum.roundtrip ok.1,sequence ok.2]

theorem same (a : Fits parts) (b : Fits pieces) (eq : vector parts = vector pieces) :
    parts = pieces := by
  rw [← restored a,eq,restored b]

theorem total (bound : ∀ x ∈ parts, x.length ≤ n) :
    (vector parts).length ≤ 8 + (2+n)*parts.length := by
  rw [vector,List.length_append,NoritoChecksum.length]
  apply Nat.add_le_add_left
  induction parts with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have h := ih fun _ mem => bound _ (List.mem_cons_of_mem _ mem)
    have small := short x
    have size := bound _ List.mem_cons_self
    omega

end SoraSwap.CompactField
