/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.NoritoChecksum

/-!
Norito COMPACT_LEN fields can exceed two prefix bytes in compiled
manifests. Ten 7-bit groups suffice for any unsigned 64-bit length.
The splitter below is only a projection. Acceptance always requires
re-encoding, so missing data, nonminimal lengths and trailers fail.
-/
namespace SoraSwap.NativeC10Compact
open NoritoChecksum (Bytes little read)

def prefixBytes : Nat → Nat → Bytes
  | 0,_ => []
  | k+1,n =>
    if n < 128 then [n.toUInt8]
    else (128 + n % 128).toUInt8 :: prefixBytes k (n / 128)

def parseLen : Nat → Bytes → Nat × Bytes
  | 0,_ | _,[] => (0,[])
  | k+1,b::bs =>
    if b.toNat < 128 then (b.toNat,bs)
    else
      let t := parseLen k bs
      (b.toNat - 128 + 128*t.1,t.2)

def pack (bs : Bytes) := prefixBytes 10 bs.length ++ bs

def split (bs : Bytes) : Bytes × Bytes :=
  let t := parseLen 10 bs
  (t.2.take t.1,t.2.drop t.1)

def fields (xs : List Bytes) := xs.flatMap pack

def parts : Nat → Bytes → List Bytes
  | 0,_ => []
  | n+1,bs =>
    let t := split bs
    t.1 :: parts n t.2

def sizeOK (x : Bytes) := x.length < 256^8
def Fits (xs : List Bytes) := ∀ x ∈ xs, sizeOK x
instance (x : Bytes) : Decidable (sizeOK x) := by unfold sizeOK; infer_instance
instance (xs : List Bytes) : Decidable (Fits xs) := by unfold Fits; infer_instance

def parse (k : Nat) (bs : Bytes) : Option (List Bytes) :=
  let xs := parts k bs
  if Fits xs ∧ fields xs = bs then some xs else none

variable {xs ys : List Bytes} {k n : Nat} {a b raw : Bytes}

theorem leading (ok : n < 128^(k+1)) (tail : Bytes) :
    parseLen (k+1) (prefixBytes (k+1) n ++ tail) = (n,tail) := by
  induction k generalizing n with
  | zero =>
    have small : n < 128 := ok
    have back : n.toUInt8.toNat = n := Nat.mod_eq_of_lt (by omega : n < 256)
    rw [prefixBytes,ite_eq_left small]
    change (if n.toUInt8.toNat < 128 then (n.toUInt8.toNat,tail) else _) = _
    rw [back,ite_eq_left small]
  | succ k ih =>
    rw [prefixBytes]
    have back (m : Nat) (h : m < 256) : m.toUInt8.toNat = m := Nat.mod_eq_of_lt h
    split
    · rename_i small
      simp [parseLen,back _ (by omega : n < 256),small]
    · rename_i large
      have low : 128 + n % 128 < 256 := by omega
      have high : n / 128 < 128^(k+1) := by rw [Nat.pow_succ 128 (k+1)] at ok; omega
      simp only [List.cons_append,parseLen,back _ low,ite_eq_right (by omega :
          ¬128 + n % 128 < 128),ih high]
      congr 1
      omega

theorem separated (ok : sizeOK a) (tail : Bytes) :
    split (pack a ++ tail) = (a,tail) := by
  have bound : a.length < 128^(9+1) := Nat.lt_of_lt_of_le ok (by decide)
  rw [split,pack,List.append_assoc,leading bound]
  simp only [List.take_left,List.drop_left]

theorem distinct (ha : sizeOK a) (hb : sizeOK b) (eq : pack a = pack b) : a = b := by
  have x := separated ha []
  rw [eq,separated hb] at x
  exact (Prod.mk.inj x).1.symm

theorem count (k : Nat) (bs : Bytes) : (parts k bs).length = k := by
  induction k generalizing bs <;> simp [parts, *]

theorem recover (ok : Fits xs) : parts xs.length (fields xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have eq : fields (a::xs) = pack a ++ fields xs := by simp [fields]
    rw [List.length_cons,parts,eq,separated (ok _ List.mem_cons_self)]
    exact congrArg (List.cons a) (ih fun _ h => ok _ (List.mem_cons_of_mem _ h))

theorem exact : parse k raw = some xs ↔ xs.length = k ∧ Fits xs ∧ fields xs = raw := by
  unfold parse
  dsimp only
  constructor
  · split
    · rename_i ok
      rintro h
      cases Option.some.inj h
      exact ⟨count ..,ok⟩
    · simp
  · rintro ⟨rfl,ok,rfl⟩
    rw [recover ok]
    simp [ok]

theorem unique (hx : Fits xs) (hy : Fits ys) (len : xs.length = ys.length)
    (eq : fields xs = fields ys) : xs = ys := by
  rw [← recover hx,len,eq,recover hy]

def vector (xs : List Bytes) := little 8 xs.length ++ fields xs

theorem vectors (hx : Fits xs) (hy : Fits ys) (a : xs.length < 256^8)
    (b : ys.length < 256^8) (eq : vector xs = vector ys) : xs = ys := by
  unfold vector at eq
  have cut := congrArg (List.take 8) eq
  rw [List.take_left' (NoritoChecksum.length ..),List.take_left' (NoritoChecksum.length ..)] at cut
  have len : xs.length = ys.length := by
    rw [← NoritoChecksum.roundtrip a,cut,NoritoChecksum.roundtrip b]
  apply unique hx hy len
  rw [len] at eq
  exact List.append_cancel_left eq

theorem boundaries :
    prefixBytes 10 127 = [127] ∧ prefixBytes 10 128 = [128,1] ∧
    prefixBytes 10 16384 = [128,128,1] ∧
    prefixBytes 10 (2^64-1) = [255,255,255,255,255,255,255,255,255,1] ∧
    parse 1 [128,0] = none ∧ parse 1 [4,1,2] = none ∧ parse 1 [0,1] = none ∧
    parse 1 [0] = some [[]] := by decide +kernel

end SoraSwap.NativeC10Compact
