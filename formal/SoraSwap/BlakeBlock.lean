/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BlakeMix

/-!
Little-endian encoding and the BLAKE2b compression function. A block
certificate fixes its bytes, the counter, both halves of every round
and the eight feed-forward words.
-/
namespace SoraSwap.BlakeBlock
open SeedHash (W)
open BlakeMix (Grid Round round)
open EdBytes (little)

def bytes (x : W) := (SeedHash.encode 8 x.toNat).reverse
def word (bs : List UInt8) : W := BitVec.ofNat 64 (little bs)

theorem width (x : W) : (bytes x).length = 8 := by
  rw [bytes,List.length_reverse,SeedHash.encode_length]

theorem decode (x : W) : word (bytes x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [word,bytes,little,List.reverse_reverse,SeedHash.decode_encode (show x.toNat < 256^8 from x.isLt),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt x.isLt]

theorem encode (bs : List UInt8) (len : bs.length = 8) : bytes (word bs) = bs := by
  obtain ⟨bound,ok⟩ := SeedHash.exact_bytes bs.reverse
  rw [List.length_reverse,len] at bound ok
  rw [bytes,word,little,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,ok,List.reverse_reverse]

def parse : Nat → List UInt8 → List W
  | 0, _ => []
  | n+1, bs => word (bs.take 8) :: parse n (bs.drop 8)

theorem reconstruct (n : Nat) (bs : List UInt8) (len : bs.length = n*8) :
    (parse n bs).length = n ∧ (parse n bs).flatMap bytes = bs := by
  induction n generalizing bs with
  | zero => simp at len; subst bs; exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨size,ok⟩ := ih (bs.drop 8) (by rw [List.length_drop]; omega)
    rw [parse,List.length_cons,size,List.flatMap_cons,ok,encode _ (by rw [List.length_take]; omega),
      List.take_append_drop]
    exact ⟨rfl,rfl⟩

theorem parsed (ws : List W) : parse ws.length (ws.flatMap bytes) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.length_cons,List.flatMap_cons,parse,List.take_append_of_le_length (by simp only [width,Nat.le_refl]),
      List.drop_append_of_le_length (by simp only [width,Nat.le_refl]),List.drop_eq_nil_of_le (by simp only [width,Nat.le_refl]),
      List.nil_append,List.take_of_length_le (by simp only [width,Nat.le_refl]),decode,ih]

def pad (bs : List UInt8) := bs ++ List.replicate (128-bs.length) 0
def data (bs : List UInt8) := parse 16 (pad bs)

theorem codec {bs : List UInt8} (small : bs.length ≤ 128) (ws : List W) :
    ws.length = 16 ∧ ws.flatMap bytes = pad bs ↔ data bs = ws := by
  constructor
  · rintro ⟨sz,eq⟩
    rw [data,← eq,← sz,parsed]
  · rintro rfl
    exact reconstruct _ _ (by rw [pad,List.length_append,List.length_replicate]; omega)

structure State where
  a : W
  b : W
  c : W
  d : W
  e : W
  f : W
  g : W
  h : W

def iv : State :=
  let x := SeedHash.initial
  ⟨BitVec.ofNat 64 x.a,BitVec.ofNat 64 x.b,BitVec.ofNat 64 x.c,BitVec.ofNat 64 x.d,
    BitVec.ofNat 64 x.e,BitVec.ofNat 64 x.f,BitVec.ofNat 64 x.g,BitVec.ofNat 64 x.h⟩

def initial : State := { iv with a := iv.a ^^^ 0x01010020 }

def beginBlock (s : State) (counter : Nat) (last : Bool) : Grid :=
  ⟨⟨s.a,s.e,iv.a,iv.e ^^^ BitVec.ofNat 64 counter⟩,
   ⟨s.b,s.f,iv.b,iv.f ^^^ BitVec.ofNat 64 (counter / 2^64)⟩,
   ⟨s.c,s.g,iv.c,if last then ~~~iv.g else iv.g⟩,
   ⟨s.d,s.h,iv.d,iv.h⟩⟩

theorem counter_exact (t : Nat) (h : t < 2^128) :
    (BitVec.ofNat 64 t).toNat + (BitVec.ofNat 64 (t / 2^64)).toNat * 2^64 = t := by
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : t / 2^64 < 2^64),
    Nat.mul_comm,Nat.mod_add_div]

def finish (s : State) (v : Grid) : State :=
  ⟨s.a ^^^ v.p.a ^^^ v.p.c,s.b ^^^ v.q.a ^^^ v.q.c,
   s.c ^^^ v.r.a ^^^ v.r.c,s.d ^^^ v.s.a ^^^ v.s.c,
   s.e ^^^ v.p.b ^^^ v.p.d,s.f ^^^ v.q.b ^^^ v.q.d,
   s.g ^^^ v.r.b ^^^ v.r.d,s.h ^^^ v.s.b ^^^ v.s.d⟩

def rounds (v : Grid) (ws : List W) : Nat → Grid
  | 0 => v
  | n+1 => round ws n (rounds v ws n)

def compress (s : State) (bs : List UInt8) (t : Nat) (last : Bool) :=
  finish s (rounds (beginBlock s t last) (data bs) 12)

def Step (s : State) (bs : List UInt8) (t : Nat) (last : Bool) (z : State) :=
  ∃ ws : List W, ∃ v : Nat → Grid,
    ws.length = 16 ∧ ws.flatMap bytes = bs ++ List.replicate (128-bs.length) 0 ∧
    v 0 = beginBlock s t last ∧ (∀ i < 12, Round ws i (v i) (v (i+1))) ∧
    z = finish s (v 12)

theorem step {bs : List UInt8} (small : bs.length ≤ 128) (s : State) (t : Nat) (last : Bool)
    (z : State) : Step s bs t last z ↔ compress s bs t last = z := by
  constructor
  · rintro ⟨ws,v,len,eq,start,trace,rfl⟩
    have same := (codec small ws).mp ⟨len,eq⟩
    have loop (i : Nat) (bound : i ≤ 12) : rounds (beginBlock s t last) ws i = v i := by
      induction i with
      | zero => exact start.symm
      | succ i ih =>
        rw [rounds,ih (by omega)]
        exact (BlakeMix.indexed ..).mp (trace i bound)
    rw [compress,same,loop 12 (by decide)]
  · rintro rfl
    have parts := (codec small (data bs)).mpr rfl
    exact ⟨data bs,rounds (beginBlock s t last) (data bs),parts.1,parts.2,rfl,
      fun _ _ => (BlakeMix.indexed ..).mpr rfl,rfl⟩

def output (s : State) := [s.a,s.b,s.c,s.d].flatMap bytes

theorem output_size (s : State) : (output s).length = 32 := by
  simp [output,width]

theorem output_words (s : State) : parse 4 (output s) = [s.a,s.b,s.c,s.d] :=
  parsed [s.a,s.b,s.c,s.d]

end SoraSwap.BlakeBlock
