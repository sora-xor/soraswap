/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Blake3Mix

/-!
BLAKE3 compression for a 32-byte chaining value or root output.
A certificate fixes the padded message words, initial state, seven
rounds, and the eight low output words. The caller supplies the block
length, chunk counter and domain flags.
-/
namespace SoraSwap.Blake3Block
open Blake3Mix (W Grid Round round)

def bytes (x : W) := (SeedHash.encode 4 x.toNat).reverse
def word (bs : List UInt8) : W := BitVec.ofNat 32 (SeedHash.decode bs.reverse)

theorem width (x : W) : (bytes x).length = 4 := by
  rw [bytes,List.length_reverse,SeedHash.encode_length]

theorem decode (x : W) : word (bytes x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [word,bytes,List.reverse_reverse,SeedHash.decode_encode (show x.toNat < 256^4 from x.isLt),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt x.isLt]

theorem encode_word (bs : List UInt8) (len : bs.length = 4) : bytes (word bs) = bs := by
  obtain ⟨bound,ok⟩ := SeedHash.exact_bytes bs.reverse
  rw [List.length_reverse,len] at bound ok
  rw [bytes,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,ok,List.reverse_reverse]

def parse : Nat → List UInt8 → List W
  | 0, _ => []
  | n+1, bs => word (bs.take 4) :: parse n (bs.drop 4)

theorem reconstruct (n : Nat) (bs : List UInt8) (len : bs.length = n*4) :
    (parse n bs).length = n ∧ (parse n bs).flatMap bytes = bs := by
  induction n generalizing bs with
  | zero => simp at len; subst bs; exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨size,ok⟩ := ih (bs.drop 4) (by rw [List.length_drop]; omega)
    rw [parse,List.length_cons,size,List.flatMap_cons,ok,encode_word _ (by rw [List.length_take]; omega),
      List.take_append_drop]
    exact ⟨rfl,rfl⟩

theorem parsed (ws : List W) : parse ws.length (ws.flatMap bytes) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.length_cons,List.flatMap_cons,parse,List.take_append_of_le_length (by simp only [width,Nat.le_refl]),
      List.drop_append_of_le_length (by simp only [width,Nat.le_refl]),List.drop_eq_nil_of_le (by simp only [width,Nat.le_refl]),
      List.nil_append,List.take_of_length_le (by simp only [width,Nat.le_refl]),decode,ih]

def pad (bs : List UInt8) := bs ++ List.replicate (64-bs.length) 0
def data (bs : List UInt8) := parse 16 (pad bs)

theorem codec {bs : List UInt8} (small : bs.length ≤ 64) (ws : List W) :
    ws.length = 16 ∧ ws.flatMap bytes = pad bs ↔ data bs = ws := by
  constructor
  · rintro ⟨sz,eq⟩
    rw [data,← eq,← sz,parsed]
  · rintro rfl
    exact reconstruct _ _ (by rw [pad,List.length_append,List.length_replicate]; omega)

structure CV where
  a : W
  b : W
  c : W
  d : W
  e : W
  f : W
  g : W
  h : W
  deriving DecidableEq, Repr

def initial : CV :=
  ⟨0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19⟩

theorem iv : initial = (let x := BodyHash.initial
    CV.mk (BitVec.ofNat 32 x.a) (BitVec.ofNat 32 x.b) (BitVec.ofNat 32 x.c)
      (BitVec.ofNat 32 x.d) (BitVec.ofNat 32 x.e) (BitVec.ofNat 32 x.f)
      (BitVec.ofNat 32 x.g) (BitVec.ofNat 32 x.h)) := by decide +kernel

def words (v : CV) := [v.a,v.b,v.c,v.d,v.e,v.f,v.g,v.h]
def encode (v : CV) := (words v).flatMap bytes

theorem length (v : CV) : (encode v).length = 32 := by
  simp [encode,words,width]

theorem encoded (v : CV) : parse 8 (encode v) = words v :=
  parsed (words v)

theorem words_injective {v w : CV} (same : words v = words w) : v = w := by
  cases v
  cases w
  simpa only [words,List.cons.injEq,and_true,CV.mk.injEq] using same

theorem encode_injective {v w : CV} (same : encode v = encode w) : v = w := by
  apply words_injective
  rw [← encoded v,← encoded w,same]

def beginBlock (v : CV) (counter len flags : Nat) : Grid :=
  ⟨⟨v.a,v.e,initial.a,BitVec.ofNat 32 counter⟩,
   ⟨v.b,v.f,initial.b,BitVec.ofNat 32 (counter / 2^32)⟩,
   ⟨v.c,v.g,initial.c,BitVec.ofNat 32 len⟩,
   ⟨v.d,v.h,initial.d,BitVec.ofNat 32 flags⟩⟩

def finish (v : Grid) : CV :=
  ⟨v.p.a ^^^ v.p.c,v.q.a ^^^ v.q.c,v.r.a ^^^ v.r.c,v.s.a ^^^ v.s.c,
   v.p.b ^^^ v.p.d,v.q.b ^^^ v.q.d,v.r.b ^^^ v.r.d,v.s.b ^^^ v.s.d⟩

def rounds (v : Grid) (ws : List W) : Nat → Grid
  | 0 => v
  | n+1 => round ws n (rounds v ws n)

def compress (v : CV) (block : List UInt8) (counter len flags : Nat) : CV :=
  finish (rounds (beginBlock v counter len flags) (data block) 7)

def Step (v : CV) (block : List UInt8) (counter len flags : Nat) (z : CV) :=
  ∃ ws : List W, ∃ s : Nat → Grid,
    ws.length = 16 ∧ ws.flatMap bytes = block ++ List.replicate (64-block.length) 0 ∧
    s 0 = beginBlock v counter len flags ∧ (∀ i < 7, Round ws i (s i) (s (i+1))) ∧
    z = finish (s 7)

theorem step {block : List UInt8} (small : block.length ≤ 64) (v : CV)
    (counter len flags : Nat) (z : CV) :
    Step v block counter len flags z ↔ compress v block counter len flags = z := by
  constructor
  · rintro ⟨ws,s,size,eq,start,trace,rfl⟩
    have same := (codec small ws).mp ⟨size,eq⟩
    have loop (i : Nat) (bound : i ≤ 7) :
        rounds (beginBlock v counter len flags) ws i = s i := by
      induction i with
      | zero => exact start.symm
      | succ i ih =>
        rw [rounds,ih (by omega)]
        exact (Blake3Mix.indexed _ _ _ _ bound).mp (trace i bound)
    rw [compress,same,loop 7 (by decide)]
  · rintro rfl
    have parts := (codec small (data block)).mpr rfl
    exact ⟨data block,rounds (beginBlock v counter len flags) (data block),parts.1,parts.2,rfl,
      fun _ h => (Blake3Mix.indexed _ _ _ _ h).mpr rfl,rfl⟩

theorem little (a b c d : UInt8) :
    (word [a,b,c,d]).toNat = a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat)) := by
  have bound := (SeedHash.exact_bytes [a,b,c,d].reverse).1
  rw [List.length_reverse] at bound
  simp only [List.length_cons,List.length_nil] at bound
  rw [show (256:Nat) ^ 4 = 2^32 by decide] at bound
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  simp only [SeedHash.decode,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.cons_append,List.foldl_cons,List.foldl_nil]
  omega

/-- A parent block decodes to both chaining values, in order. -/
theorem parent (x y : CV) : data (encode x ++ encode y) = words x ++ words y := by
  have len : (encode x ++ encode y).length = 64 := by rw [List.length_append,length,length]
  apply (codec (Nat.le_of_eq len) _).mp
  rw [List.flatMap_append,pad,len]
  exact ⟨rfl,by simp [encode]⟩

theorem counter_exact (t : Nat) (h : t < 2^64) :
    (BitVec.ofNat 32 t).toNat + (BitVec.ofNat 32 (t / 2^32)).toNat * 2^32 = t := by
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : t / 2^32 < 2^32),
    Nat.mul_comm,Nat.mod_add_div]

/-- Read the four columns back in ordinary word order. -/
def state (v : Grid) :=
  [v.p.a,v.q.a,v.r.a,v.s.a,v.p.b,v.q.b,v.r.b,v.s.b,
   v.p.c,v.q.c,v.r.c,v.s.c,v.p.d,v.q.d,v.r.d,v.s.d]

theorem state_injective {v w : Grid} (eq : state v = state w) : v = w := by
  obtain ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩ := v
  obtain ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩ := w
  simp only [state,List.cons.injEq] at eq
  rcases eq with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_⟩
  rfl

theorem starting (v : CV) {counter len flags : Nat}
    (small : counter < 2^64) (size : len ≤ 64) (mask : flags < 256) :
    (state (beginBlock v counter len flags)).map BitVec.toNat =
      ((words v ++ (words initial).take 4).map BitVec.toNat) ++
        [counter % 2^32,counter / 2^32,len,flags] := by
  simp only [state,beginBlock,List.map_cons,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : counter / 2^32 < 2^32),
    Nat.mod_eq_of_lt (by omega : len < 2^32),Nat.mod_eq_of_lt (by omega : flags < 2^32)]
  rfl

theorem feed (v : Grid) :
    words (finish v) = List.zipWith (· ^^^ ·) ((state v).take 8) ((state v).drop 8) :=
  rfl

theorem trace {block : List UInt8} (small : block.length ≤ 64) (v : CV)
    (counter len flags : Nat) (z : CV) :
    compress v block counter len flags = z ↔ ∃ ws : List W, ∃ s : Nat → Grid,
      ws.length = 16 ∧ ws.flatMap bytes = pad block ∧
      state (s 0) = words v ++ (words initial).take 4 ++
        [BitVec.ofNat 32 counter,BitVec.ofNat 32 (counter / 2^32),
          BitVec.ofNat 32 len,BitVec.ofNat 32 flags] ∧
      (∀ i < 7, Round ws i (s i) (s (i+1))) ∧
      words z = List.zipWith (· ^^^ ·) ((state (s 7)).take 8) ((state (s 7)).drop 8) := by
  rw [← step small]
  constructor
  · rintro ⟨ws,s,n,bytes,first,rounds,rfl⟩
    exact ⟨ws,s,n,bytes,by rw [first]; rfl,rounds,feed _⟩
  · rintro ⟨ws,s,n,bytes,first,rounds,last⟩
    rw [← feed] at last
    exact ⟨ws,s,n,bytes,state_injective first,rounds,words_injective last⟩

/-- Portable BLAKE3 single-block root, using CHUNK_START | CHUNK_END | ROOT. -/
theorem empty_root : encode (compress initial [] 0 0 11) =
    [0xaf,0x13,0x49,0xb9,0xf5,0xf9,0xa1,0xa6,0xa0,0x40,0x4d,0xea,0x36,0xdc,0xc9,0x49,
     0x9b,0xcb,0x25,0xc9,0xad,0xc1,0x12,0xb7,0xcc,0x9a,0x93,0xca,0xe4,0x1f,0x32,0x62] := by
  decide +kernel

theorem full_root : encode (compress initial ((List.range 64).map Nat.toUInt8) 0 64 11) =
    [0x4e,0xed,0x71,0x41,0xea,0x4a,0x5c,0xd4,0xb7,0x88,0x60,0x6b,0xd2,0x3f,0x46,0xe2,
     0x12,0xaf,0x9c,0xac,0xeb,0xac,0xdc,0x7d,0x1f,0x4c,0x6d,0xc7,0xf2,0x51,0x1b,0x98] := by
  decide +kernel

end SoraSwap.Blake3Block
