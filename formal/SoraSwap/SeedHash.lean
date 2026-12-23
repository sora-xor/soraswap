/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SigningBoundary

/-!
The SHA-512 input to Ed25519 key derivation is exactly one 32-byte seed.
RFC 8032 §5.1.5 and RFC 6234 §§4.2, 5.2, 6.3 and 6.4.
This is an executable model. It makes no constant-time or hardness claim.
-/
namespace SoraSwap.SeedHash
open SigningBoundary (Seed)

def modulus : Nat := 2^64

def encode : Nat → Nat → List UInt8
  | 0, _ => []
  | n+1, x => encode n (x / 256) ++ [x.toUInt8]

def decode (xs : List UInt8) := xs.foldl (fun n b => n * 256 + b.toNat) 0

def pad (seed : Seed) := seed.val ++ [128] ++ List.replicate 79 0 ++ encode 16 256

def parse : Nat → List UInt8 → List Nat
  | 0, _ => []
  | n+1, xs => decode (xs.take 8) :: parse n (xs.drop 8)

def word (ws : List Nat) (i : Nat) := ws[i]?.getD 0

def rot (x n : Nat) := ((x >>> n) ||| (x <<< (64-n))) % modulus

def small0 (x : Nat) := rot x 1 ^^^ rot x 8 ^^^ (x >>> 7)
def small1 (x : Nat) := rot x 19 ^^^ rot x 61 ^^^ (x >>> 6)
def big0 (x : Nat) := rot x 28 ^^^ rot x 34 ^^^ rot x 39
def big1 (x : Nat) := rot x 14 ^^^ rot x 18 ^^^ rot x 41
def choose (x y z : Nat) := (x &&& y) ^^^ ((x ^^^ (modulus - 1)) &&& z)
def majority (x y z : Nat) := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def next (ws : List Nat) (i : Nat) :=
  (small1 (word ws (i-2)) + word ws (i-7) +
    small0 (word ws (i-15)) + word ws (i-16)) % modulus

def extend (ws : List Nat) : Nat → List Nat
  | 0 => ws
  | n+1 =>
    let prev := extend ws n
    prev ++ [next prev (16+n)]

def schedule (seed : Seed) := extend (parse 16 (pad seed)) 64

def constants : List Nat :=
  [0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
   0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
   0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
   0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
   0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
   0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
   0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
   0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
   0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
   0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
   0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
   0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
   0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
   0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
   0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
   0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
   0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
   0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
   0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
   0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

structure State where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  h : Nat

def initial : State :=
  ⟨0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩

def round (s : State) (k w : Nat) : State :=
  let t1 := (s.h + big1 s.e + choose s.e s.f s.g + k + w) % modulus
  let t2 := (big0 s.a + majority s.a s.b s.c) % modulus
  ⟨(t1 + t2) % modulus, s.a, s.b, s.c, (s.d + t1) % modulus, s.e, s.f, s.g⟩

def working (s : State) := [s.a,s.b,s.c,s.d,s.e,s.f,s.g,s.h]

def run (ws : List Nat) :=
  (constants.zip ws).foldl (fun s kw => round s kw.1 kw.2) initial

def finish (s : State) :=
  ((working initial).zipWith (fun x y => (x+y) % modulus) (working s)).flatMap (encode 8)

def digest (seed : Seed) := finish (run (schedule seed))


theorem encode_length (n x : Nat) : (encode n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [encode,ih]

theorem decode_append (xs : List UInt8) (b : UInt8) :
    decode (xs ++ [b]) = decode xs * 256 + b.toNat := by
  rw [decode,List.foldl_append]; rfl

theorem decode_encode {n x : Nat} (bound : x < 256^n) : decode (encode n x) = x := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bound)
    subst x; rfl
  | succ n ih =>
    rw [Nat.pow_succ] at bound
    rw [encode,decode_append,ih ((Nat.div_lt_iff_lt_mul (by decide)).mpr bound)]
    change x / 256 * 256 + x % 256 = x
    rw [Nat.mul_comm,Nat.div_add_mod]

theorem exact_bytes (xs : List UInt8) :
    decode xs < 256^xs.length ∧ encode xs.length (decode xs) = xs := by
  suffices back : ∀ ys : List UInt8,
      decode ys.reverse < 256^ys.reverse.length ∧
        encode ys.reverse.length (decode ys.reverse) = ys.reverse by
    simpa using back xs.reverse
  intro ys
  induction ys with
  | nil => exact ⟨by decide,rfl⟩
  | cons b ys ih =>
    rw [List.reverse_cons,decode_append,List.length_append,List.length_singleton,Nat.pow_succ]
    have byte : b.toNat < 256 := UInt8.toNat_lt b
    refine ⟨by omega, ?_⟩
    rw [encode,Nat.mul_comm (decode ys.reverse),Nat.mul_add_div (by decide),
      Nat.div_eq_of_lt byte,Nat.add_zero,ih.2]
    have last : (256 * decode ys.reverse + b.toNat).toUInt8 = b := by
      apply UInt8.toNat_inj.mp
      exact (Nat.mul_add_mod 256 _ _).trans (Nat.mod_eq_of_lt byte)
    rw [last]

theorem padding (seed : Seed) :
    (pad seed).length = 128 ∧ (pad seed).take 32 = seed.val ∧
    (pad seed).drop 32 = [128] ++ List.replicate 79 0 ++ encode 16 (8 * seed.val.length) ∧
    decode ((pad seed).drop 112) = 8 * seed.val.length := by
  have bits : 8 * seed.val.length = 256 := by rw [seed.property]
  have full : pad seed = seed.val ++ ([128] ++ List.replicate 79 0 ++ encode 16 256) := by
    simp only [pad,List.append_assoc]
  rw [bits,full]
  have suffix : (seed.val ++ ([128] ++ List.replicate 79 0 ++ encode 16 256)).drop 32 =
      [128] ++ List.replicate 79 0 ++ encode 16 256 := by
    rw [List.drop_append_of_le_length (Nat.le_of_eq seed.property.symm),
      List.drop_eq_nil_of_le (Nat.le_of_eq seed.property),List.nil_append]
  refine ⟨by simp [encode_length,seed.property], ?_,suffix,?_⟩
  · rw [List.take_append_of_le_length (Nat.le_of_eq seed.property.symm),
      List.take_of_length_le (Nat.le_of_eq seed.property)]
  · rw [show 112 = 32 + 80 from rfl, ← List.drop_drop,suffix]
    exact decode_encode (by decide : 256 < 256^16)

theorem parsed (n : Nat) (xs : List UInt8) (full : xs.length = n * 8) :
    (parse n xs).length = n ∧ (parse n xs).flatMap (encode 8) = xs ∧
      ∀ w ∈ parse n xs, w < modulus := by
  induction n generalizing xs with
  | zero =>
    simp at full
    subst xs
    simp [parse]
  | succ n ih =>
    have head : (xs.take 8).length = 8 := by rw [List.length_take]; omega
    obtain ⟨size,bytes,words⟩ := ih (xs.drop 8) (by rw [List.length_drop]; omega)
    have h := exact_bytes (xs.take 8)
    rw [head] at h
    rw [parse,List.length_cons,size,List.flatMap_cons,h.2,bytes,List.take_append_drop]
    exact ⟨rfl,rfl, List.forall_mem_cons.mpr ⟨h.1,words⟩⟩

theorem digest_length (seed : Seed) : (digest seed).length = 64 := by
  simp [digest,finish,working,encode_length]

/-- In the first sixteen slots the schedule contains the message words.
    Every later word is computed from four earlier schedule entries. -/
structure Expanded (base ws : List Nat) : Prop where
  input : ∀ i < 16, word ws i = word base i
  rule : ∀ i, 16 ≤ i → i < ws.length → word ws i = next ws i
  size : ∀ w ∈ ws, w < modulus

theorem next_prefix {xs ys : List Nat} {i : Nat} (start : 16 ≤ i)
    (same : ∀ j < i, word xs j = word ys j) : next xs i = next ys i := by
  rw [next,next,same (i-2) (by omega),same (i-7) (by omega),
    same (i-15) (by omega),same (i-16) (by omega)]

theorem extended {base : List Nat} (len : base.length = 16)
    (small : ∀ w ∈ base, w < modulus) (n : Nat) :
    (extend base n).length = 16+n ∧ Expanded base (extend base n) := by
  induction n with
  | zero =>
    rw [extend]
    exact ⟨len,fun _ _ => rfl,fun _ _ _ => by omega,small⟩
  | succ n ih =>
    let xs := extend base n
    let w := next xs (16+n)
    have before : xs.length = 16+n := ih.1
    have stable (j : Nat) (hj : j < 16+n) : word (xs ++ [w]) j = word xs j := by
      rw [word,List.getElem?_append_left (by omega)]; rfl
    change (xs ++ [w]).length = 16+(n+1) ∧ Expanded base (xs ++ [w])
    have size : (xs ++ [w]).length = 16+(n+1) := by simp [before,Nat.add_assoc]
    refine ⟨size,fun i hi => (stable i (by omega)).trans (ih.2.input i hi),?_,?_⟩
    · intro i low high
      rw [next_prefix (ys := xs) low (fun j hj => stable j (by omega))]
      by_cases h : i < 16+n
      · rw [stable i h]
        exact ih.2.rule i low (by omega)
      · have last : i = 16+n := by omega
        rw [last,word,List.getElem?_append_right (by omega),before,Nat.sub_self]
        rfl
    · rw [List.forall_mem_append]
      refine ⟨ih.2.size,?_⟩
      intro y hy
      obtain rfl := List.mem_singleton.mp hy
      exact Nat.mod_lt _ (by decide : 0 < modulus)

theorem generated (seed : Seed) :
    (schedule seed).length = 80 ∧ Expanded (parse 16 (pad seed)) (schedule seed) := by
  have base := parsed 16 (pad seed) (padding seed).1
  exact extended base.1 base.2.2 64

theorem unique {base xs ys : List Nat} (one : Expanded base xs)
    (two : Expanded base ys) (len : xs.length = ys.length) : xs = ys := by
  have byIndex : ∀ i, i < xs.length → word xs i = word ys i := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      by_cases start : i < 16
      · exact (one.input i start).trans (two.input i start).symm
      · rw [one.rule i (by omega) hi,two.rule i (by omega) (by omega)]
        exact next_prefix (by omega) fun j hj => ih j hj (by omega)
  apply List.ext_getElem len
  intro i hi hj
  have h := byIndex i hi
  rw [word,word,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at h
  exact h

/-- Independent certificates for the SHA-512 tables. Trial division is
    used only on the public numbers from 0 through 409. -/
def prime (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range n).all fun k => decide (k < 2 ∨ n % k ≠ 0)

theorem prime_iff (n : Nat) :
    prime n = true ↔ 2 ≤ n ∧ ∀ k < n, 2 ≤ k → n % k ≠ 0 := by
  simp only [prime,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  exact and_congr_right fun _ => forall_congr' fun k =>
    forall_congr' fun _ => by omega

def primes := (List.range 410).filter prime

def rootTest (degree p w : Nat) :=
  let integer := ((List.range 8).find? fun i => decide (p < (i+1)^degree)).getD 8
  let approx := integer * modulus + w
  let scaled := p * modulus^degree
  decide (w < modulus ∧ approx^degree ≤ scaled ∧ scaled < (approx+1)^degree)

def table (degree : Nat) (ws : List Nat) : Bool :=
  (primes.zip ws).all fun pair => rootTest degree pair.1 pair.2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem tables :
    primes.length = 80 ∧ constants.length = 80 ∧ (working initial).length = 8 ∧
      table 2 (working initial) = true ∧ table 3 constants = true := by
  decide +kernel

theorem fractional {n : Nat} {ws : List Nat} (h : table n ws = true) (i : Nat)
    (hp : i < primes.length) (hw : i < ws.length) :
    ws[i] < modulus ∧ ∃ a, (a * modulus + ws[i])^n ≤ primes[i] * modulus^n ∧
      primes[i] * modulus^n < (a * modulus + ws[i] + 1)^n := by
  have mem := List.getElem_mem (l := primes.zip ws) (n := i) (by rw [List.length_zip]; omega)
  have ok := List.all_eq_true.mp h _ mem
  rw [List.getElem_zip] at ok
  unfold rootTest at ok
  simp only [decide_eq_true_eq] at ok
  exact ⟨ok.1,_,ok.2.1,ok.2.2⟩

/-- A trace gives the eight working words before each round and after the last. -/
structure Trace (ws : List Nat) (states : Nat → State) : Prop where
  start : states 0 = initial
  step : ∀ i < 80, states (i+1) = round (states i) (word constants i) (word ws i)

def partialRun (ws : List Nat) (t : Nat) :=
  ((constants.zip ws).take t).foldl (fun s kw => round s kw.1 kw.2) initial

theorem rounds {ws : List Nat} (len : ws.length = 80) :
    Trace ws (partialRun ws) ∧ partialRun ws 80 = run ws := by
  have k : constants.length = 80 := by decide +kernel
  have length : (constants.zip ws).length = 80 := by simp [k,len]
  refine ⟨⟨rfl,?_⟩,?_⟩
  · intro i hi
    have step := List.take_succ_eq_append_getElem (l := constants.zip ws) (i := i) (by omega)
    rw [partialRun,step,List.foldl_append,List.getElem_zip,word,word,
      List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)]
    rfl
  · rw [partialRun,List.take_of_length_le (Nat.le_of_eq length)]
    rfl

theorem deterministic {ws : List Nat} {left right : Nat → State}
    (one : Trace ws left) (two : Trace ws right) (t : Nat) (bound : t ≤ 80) :
    left t = right t := by
  induction t with
  | zero => exact one.start.trans two.start.symm
  | succ t ih => rw [one.step t bound,two.step t bound,ih (by omega)]

def Valid (s : State) :=
  s.a < modulus ∧ s.b < modulus ∧ s.c < modulus ∧ s.d < modulus ∧
  s.e < modulus ∧ s.f < modulus ∧ s.g < modulus ∧ s.h < modulus

theorem in_range {ws : List Nat} {states : Nat → State}
    (trace : Trace ws states) (i : Nat) (bound : i ≤ 80) : Valid (states i) := by
  induction i with
  | zero => rw [trace.start,Valid]; decide +kernel
  | succ i ih =>
    obtain ⟨a,b,c,_,e,f,g,_⟩ := ih (by omega)
    have pos : 0 < modulus := by decide
    rw [trace.step i bound]
    exact ⟨Nat.mod_lt _ pos,a,b,c,Nat.mod_lt _ pos,e,f,g⟩

/-- Declarative single-block SHA-512. A witness is a complete schedule
    and the working words of the eighty indexed rounds. -/
def Conforms (seed : Seed) (bytes : List UInt8) : Prop :=
  ∃ ws states, ws.length = 80 ∧ Expanded (parse 16 (pad seed)) ws ∧
    Trace ws states ∧ finish (states 80) = bytes

theorem conforms (seed : Seed) (bytes : List UInt8) :
    Conforms seed bytes ↔ digest seed = bytes := by
  obtain ⟨len,structureOK⟩ := generated seed
  obtain ⟨steps,last⟩ := rounds len
  constructor
  · rintro ⟨ws,states,size,ok,trace,rfl⟩
    have eq := unique ok structureOK (size.trans len.symm)
    subst ws
    rw [digest,← last,deterministic steps trace 80 (by decide)]
  · rintro rfl
    exact ⟨_,_,len,structureOK,steps,congrArg finish last⟩

/-- Independent fixed-width formulation of message expansion and
    compression. A rotation wraps at bit 64. Complement is bitwise. -/
abbrev W := BitVec 64

theorem rotation (x : W) (n : Nat) (h : n < 64) : rot x.toNat n = (x.rotateRight n).toNat := by
  rw [rot,modulus,Nat.or_mod_two_pow,BitVec.toNat_rotateRight,Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) x.isLt)]

def expand64 (x y z w : W) : W :=
  (x.rotateRight 19 ^^^ x.rotateRight 61 ^^^ (x >>> 6)) + y +
    (z.rotateRight 1 ^^^ z.rotateRight 8 ^^^ (z >>> 7)) + w

theorem expansion (x y z w : W) :
    (small1 x.toNat + y.toNat + small0 z.toNat + w.toNat) % modulus =
      (expand64 x y z w).toNat := by
  simp only [small0,small1,expand64,modulus,rotation _ _ (by decide : 19 < 64),
    rotation _ _ (by decide : 61 < 64),rotation _ _ (by decide : 1 < 64),
    rotation _ _ (by decide : 8 < 64),BitVec.toNat_add,BitVec.toNat_xor,
    BitVec.toNat_ushiftRight,Nat.mod_add_mod]

theorem complement (x : W) : x.toNat ^^^ (modulus - 1) = (~~~x).toNat := by
  rw [← BitVec.xor_allOnes,BitVec.toNat_xor,BitVec.toNat_allOnes]; rfl

def round64 (a b c d e f g h k w : W) : State :=
  let t1 := h + (e.rotateRight 14 ^^^ e.rotateRight 18 ^^^ e.rotateRight 41) +
    ((e &&& f) ^^^ ((~~~e) &&& g)) + k + w
  let t2 := (a.rotateRight 28 ^^^ a.rotateRight 34 ^^^ a.rotateRight 39) +
    ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
  ⟨(t1 + t2).toNat,a.toNat,b.toNat,c.toNat,(d + t1).toNat,e.toNat,f.toNat,g.toNat⟩

theorem compression (a b c d e f g h k w : W) :
    round ⟨a.toNat,b.toNat,c.toNat,d.toNat,e.toNat,f.toNat,g.toNat,h.toNat⟩ k.toNat w.toNat =
      round64 a b c d e f g h k w := by
  simp only [round,round64,big0,big1,choose,majority,complement,
    rotation _ _ (by decide : 14 < 64),rotation _ _ (by decide : 18 < 64),
    rotation _ _ (by decide : 41 < 64),rotation _ _ (by decide : 28 < 64),
    rotation _ _ (by decide : 34 < 64),rotation _ _ (by decide : 39 < 64),
    BitVec.toNat_add,BitVec.toNat_and,BitVec.toNat_xor]
  simp only [modulus,Nat.mod_add_mod,Nat.add_mod_mod]

/-- Published test 1, RFC 8032 §7.1. -/
def vector : Seed :=
  ⟨[0x9d, 0x61, 0xb1, 0x9d, 0xef, 0xfd, 0x5a, 0x60,
   0xba, 0x84, 0x4a, 0xf4, 0x92, 0xec, 0x2c, 0xc4,
   0x44, 0x49, 0xc5, 0x69, 0x7b, 0x32, 0x69, 0x19,
   0x70, 0x3b, 0xac, 0x03, 0x1c, 0xae, 0x7f, 0x60],rfl⟩

def expected : List UInt8 :=
  [0x35, 0x7c, 0x83, 0x86, 0x4f, 0x28, 0x33, 0xcb,
   0x42, 0x7a, 0x2e, 0xf1, 0xc0, 0x0a, 0x01, 0x3c,
   0xfd, 0xff, 0x27, 0x68, 0xd9, 0x80, 0xc0, 0xa3,
   0xa5, 0x20, 0xf0, 0x06, 0x90, 0x4d, 0xe9, 0x0f,
   0x9b, 0x4f, 0x0a, 0xfe, 0x28, 0x0b, 0x74, 0x6a,
   0x77, 0x86, 0x84, 0xe7, 0x54, 0x42, 0x50, 0x20,
   0x57, 0xb7, 0x47, 0x3a, 0x03, 0xf0, 0x8f, 0x96,
   0xf5, 0xa3, 0x8e, 0x92, 0x87, 0xe0, 0x1f, 0x8f]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem vector_digest : digest vector = expected := by decide +kernel

end SoraSwap.SeedHash
