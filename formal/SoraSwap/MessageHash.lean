/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SeedHash

/-!
SHA-512 for byte-aligned public messages of less than 2^128 bits.
RFC 6234 §§4.2, 5.2, 6.3, 6.4. Each 128-byte block uses the schedule,
constants and compression step of SeedHash. Only the first block starts
from the fixed initialization vector.
-/
namespace SoraSwap.MessageHash
open SeedHash (State modulus encode decode parse extend Expanded round constants word
  working initial Valid)

def count (n : Nat) := (n + 16) / 128 + 1
def zeros (n : Nat) := 127 - ((n + 16) % 128)

def pad (msg : List UInt8) :=
  msg ++ [128] ++ List.replicate (zeros msg.length) 0 ++ encode 16 (8 * msg.length)

def chunks : Nat → List UInt8 → List (List UInt8)
  | 0, _ => []
  | n+1, xs => xs.take 128 :: chunks n (xs.drop 128)

def blocks (msg : List UInt8) := chunks (count msg.length) (pad msg)

def feed (x y : State) : State :=
  ⟨(x.a + y.a) % modulus,(x.b + y.b) % modulus,
   (x.c + y.c) % modulus,(x.d + y.d) % modulus,
   (x.e + y.e) % modulus,(x.f + y.f) % modulus,
   (x.g + y.g) % modulus,(x.h + y.h) % modulus⟩

def schedule (block : List UInt8) := extend (parse 16 block) 64

def run (s : State) (ws : List Nat) :=
  (constants.zip ws).foldl (fun x kw => round x kw.1 kw.2) s

def compress (s : State) (block : List UInt8) := feed s (run s (schedule block))

def process (s : State) (bs : List (List UInt8)) := bs.foldl compress s

def output (s : State) := (working s).flatMap (encode 8)

def digest (msg : List UInt8) := output (process initial (blocks msg))

theorem digest_length (msg : List UInt8) : (digest msg).length = 64 := by
  simp [digest,output,working,SeedHash.encode_length]

theorem aligned (msg : List UInt8) : (pad msg).length = count msg.length * 128 := by
  simp only [pad,List.length_append,List.length_singleton,List.length_replicate,
    SeedHash.encode_length,count,zeros]
  omega

/-- A byte with one high bit, the shortest zero fill to reach the
    112-byte position, then the 128-bit big-endian original bit length. -/
def Padding (msg padded : List UInt8) :=
  ∃ k trailer, k < 128 ∧ trailer.length = 16 ∧ decode trailer = 8 * msg.length ∧
    padded = msg ++ [128] ++ List.replicate k 0 ++ trailer ∧ padded.length % 128 = 0

theorem padding (msg padded : List UInt8) :
    Padding msg padded ↔ msg.length < 2^125 ∧ padded = pad msg := by
  constructor
  · rintro ⟨k,trailer,short,size,bits,rfl,whole⟩
    have roundtrip := SeedHash.exact_bytes trailer
    rw [bits,size] at roundtrip
    simp only [List.length_append,List.length_replicate,List.length_singleton,size] at whole
    have len : k = zeros msg.length := by unfold zeros; omega
    exact ⟨by omega, by rw [pad,len,roundtrip.2]⟩
  · rintro ⟨bound,rfl⟩
    exact ⟨zeros msg.length,encode 16 (8 * msg.length),by unfold zeros; omega,
      SeedHash.encode_length ..,SeedHash.decode_encode (by omega),rfl,
      by rw [aligned,Nat.mul_mod_left]⟩

theorem chunked (n : Nat) (xs : List UInt8) (size : xs.length = n * 128) :
    (chunks n xs).length = n ∧ (chunks n xs).flatten = xs ∧
      ∀ b ∈ chunks n xs, b.length = 128 := by
  induction n generalizing xs with
  | zero =>
    simp at size
    subst xs
    simp [chunks]
  | succ n ih =>
    obtain ⟨num,eq,all⟩ := ih (xs.drop 128) (by rw [List.length_drop]; omega)
    rw [chunks,List.length_cons,num,List.flatten_cons,eq,List.take_append_drop,
      List.forall_mem_cons,List.length_take]
    exact ⟨rfl,rfl,by omega,all⟩

theorem assemble {bs : List (List UInt8)} (full : ∀ b ∈ bs, b.length = 128) :
    bs.flatten.length = bs.length * 128 ∧ chunks bs.length bs.flatten = bs := by
  induction bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    rw [List.forall_mem_cons] at full
    obtain ⟨len,exactSplit⟩ := ih full.2
    rw [List.flatten_cons,List.length_append,List.length_cons,len,full.1,chunks,
      ← full.1,List.take_left,List.drop_left,exactSplit,full.1]
    exact ⟨by omega,rfl⟩

def Partition (msg : List UInt8) (bs : List (List UInt8)) :=
  Padding msg bs.flatten ∧ ∀ b ∈ bs, b.length = 128

theorem partition (msg : List UInt8) (bs : List (List UInt8)) :
    Partition msg bs ↔ msg.length < 2^125 ∧ bs = blocks msg := by
  rw [Partition,padding]
  constructor
  · rintro ⟨⟨small,eq⟩,full⟩
    obtain ⟨len,split⟩ := assemble full
    rw [eq,aligned] at len
    have same : count msg.length = bs.length := by omega
    exact ⟨small,by rw [blocks,same,← eq,split]⟩
  · rintro ⟨small,rfl⟩
    have parsed := chunked _ _ (aligned msg)
    exact ⟨⟨small,parsed.2.1⟩,parsed.2.2⟩

/-- Per-block working words start with the previous chaining value. -/
structure Trace (s : State) (ws : List Nat) (states : Nat → State) : Prop where
  start : states 0 = s
  step : ∀ i < 80, states (i+1) = round (states i) (word constants i) (word ws i)

def partialRun (s : State) (ws : List Nat) (t : Nat) :=
  ((constants.zip ws).take t).foldl (fun x kw => round x kw.1 kw.2) s

theorem rounds (s : State) {ws : List Nat} (len : ws.length = 80) :
    Trace s ws (partialRun s ws) ∧ partialRun s ws 80 = run s ws := by
  have k := SeedHash.tables.2.1
  have size : (constants.zip ws).length = 80 := by simp [k,len]
  refine ⟨⟨rfl,?_⟩,?_⟩
  · intro i hi
    have step := List.take_succ_eq_append_getElem (l := constants.zip ws) (i := i) (by omega)
    rw [partialRun,step,List.foldl_append,List.getElem_zip,word,word,
      List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)]
    rfl
  · rw [partialRun,List.take_of_length_le (Nat.le_of_eq size)]; rfl

theorem round_unique {s : State} {ws : List Nat} {left right : Nat → State}
    (one : Trace s ws left) (two : Trace s ws right) (t : Nat) (bound : t ≤ 80) :
    left t = right t := by
  induction t with
  | zero => exact one.start.trans two.start.symm
  | succ t ih => rw [one.step t bound,two.step t bound,ih (by omega)]

theorem in_range {s : State} {ws : List Nat} {states : Nat → State}
    (start : Valid s) (steps : Trace s ws states) (t : Nat) (bound : t ≤ 80) :
    Valid (states t) := by
  induction t with
  | zero => rw [steps.start]; exact start
  | succ t ih =>
    obtain ⟨a,b,c,_,e,f,g,_⟩ := ih (by omega)
    have pos : 0 < modulus := by decide
    rw [steps.step t bound]
    exact ⟨Nat.mod_lt _ pos,a,b,c,Nat.mod_lt _ pos,e,f,g⟩

theorem fed (s t : State) : Valid (feed s t) := by
  unfold Valid feed
  exact ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),
    Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),
    Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩

theorem words (s t : State) :
    working (feed s t) = (working s).zipWith (fun x y => (x + y) % modulus) (working t) := by
  rfl

def Step (s : State) (block : List UInt8) (z : State) :=
  ∃ ws states, ws.length = 80 ∧ Expanded (parse 16 block) ws ∧
    Trace s ws states ∧ (∀ i ≤ 80, Valid (states i)) ∧ z = feed s (states 80)

theorem step {s z : State} {block : List UInt8} (start : Valid s)
    (size : block.length = 128) : Step s block z ↔ z = compress s block := by
  have base := SeedHash.parsed 16 block size
  have computation : (schedule block).length = 80 ∧
      Expanded (parse 16 block) (schedule block) := SeedHash.extended base.1 base.2.2 64
  obtain ⟨runSteps,last⟩ := rounds s computation.1
  constructor
  · rintro ⟨ws,states,len,expanded,steps,_,rfl⟩
    have eq := SeedHash.unique expanded computation.2 (len.trans computation.1.symm)
    subst ws
    rw [compress,← last,round_unique runSteps steps 80 (by decide)]
  · rintro rfl
    exact ⟨_,_,computation.1,computation.2,runSteps,in_range start runSteps,
      congrArg (feed s) last.symm⟩

/-- The feed-forward of each block is the initial state of the next. -/
inductive Chain : State → List (List UInt8) → State → Prop where
  | nil (s : State) : Chain s [] s
  | cons {s u z : State} {b : List UInt8} {bs : List (List UInt8)} :
      Step s b u → Chain u bs z → Chain s (b :: bs) z

theorem composition {s z : State} {xs ys : List (List UInt8)} :
    Chain s (xs ++ ys) z ↔ ∃ u, Chain s xs u ∧ Chain u ys z := by
  induction xs generalizing s with
  | nil =>
    refine ⟨fun h => ⟨s,.nil _,h⟩,?_⟩
    rintro ⟨_,h,r⟩
    cases h; exact r
  | cons b bs ih =>
    constructor
    · intro run
      cases run with
      | cons first rest =>
        obtain ⟨u,before,after⟩ := ih.mp rest
        exact ⟨u,.cons first before,after⟩
    · rintro ⟨u,h,tail⟩
      cases h with
      | cons first rest => exact .cons first (ih.mpr ⟨u,rest,tail⟩)

theorem chain {s z : State} {bs : List (List UInt8)} (start : Valid s)
    (full : ∀ b ∈ bs, b.length = 128) :
    Chain s bs z ↔ z = process s bs := by
  induction bs generalizing s with
  | nil =>
    exact ⟨fun h => by cases h; rfl,fun h => by cases h; exact .nil _⟩
  | cons b bs ih =>
    rw [List.forall_mem_cons] at full
    rw [process,List.foldl_cons]
    have next : Valid (compress s b) := fed s (run s (schedule b))
    constructor
    · intro run
      cases run with
      | cons one tail =>
        obtain rfl := (step start full.1).mp one
        exact (ih next full.2).mp tail
    · intro eq
      exact .cons ((step start full.1).mpr rfl) ((ih next full.2).mpr eq)

theorem append (s : State) (xs ys : List (List UInt8)) :
    process s (xs ++ ys) = process (process s xs) ys :=
  List.foldl_append

theorem occurrence {s z : State} {bs left right : List (List UInt8)} {block : List UInt8}
    (trace : Chain s bs z) (cut : bs = left ++ block :: right) :
    ∃ u v, Chain s left u ∧ Step u block v ∧ Chain v right z := by
  subst bs
  obtain ⟨u,pre,tail⟩ := composition.mp trace
  cases tail with
  | cons one rest => exact ⟨u,_,pre,one,rest⟩

def Conforms (msg bytes : List UInt8) :=
  ∃ bs z, Partition msg bs ∧ Chain initial bs z ∧ output z = bytes

theorem exact (msg bytes : List UInt8) :
    Conforms msg bytes ↔ msg.length < 2^125 ∧ digest msg = bytes := by
  have start : Valid initial := by unfold Valid; decide +kernel
  constructor
  · rintro ⟨bs,z,parts,trace,rfl⟩
    obtain ⟨bound,rfl⟩ := (partition _ _).mp parts
    rw [digest,(chain start parts.2).mp trace]
    exact ⟨bound,rfl⟩
  · rintro ⟨bound,rfl⟩
    have parts := (partition msg (blocks msg)).mpr ⟨bound,rfl⟩
    exact ⟨_,_,parts,(chain start parts.2).mpr rfl,rfl⟩

theorem conforms (msg bytes : List UInt8) (bound : msg.length < 2^125) :
    Conforms msg bytes ↔ digest msg = bytes := by
  rw [exact,and_iff_right bound]

theorem single (seed : SigningBoundary.Seed) :
    blocks seed.val = [SeedHash.pad seed] := by
  have padded : pad seed.val = SeedHash.pad seed := by
    rw [pad,seed.property]
    rfl
  have len := (SeedHash.padding seed).1
  rw [blocks,seed.property,padded,show count 32 = 1 from rfl,chunks,
    List.take_of_length_le (Nat.le_of_eq len),chunks]

theorem finish (s : State) : output (feed initial s) = SeedHash.finish s := by
  rw [output,words,SeedHash.finish]

theorem agreement (seed : SigningBoundary.Seed) :
    digest seed.val = SeedHash.digest seed := by
  rw [digest,single,process,List.foldl_cons,List.foldl_nil,compress,finish]
  rfl

/-- R followed by the public key for RFC 8032 §7.1 test 1.
    Its message is empty. -/
def challenge1 : List UInt8 :=
  [0xe5, 0x56, 0x43, 0x00, 0xc3, 0x60, 0xac, 0x72,
   0x90, 0x86, 0xe2, 0xcc, 0x80, 0x6e, 0x82, 0x8a,
   0x84, 0x87, 0x7f, 0x1e, 0xb8, 0xe5, 0xd9, 0x74,
   0xd8, 0x73, 0xe0, 0x65, 0x22, 0x49, 0x01, 0x55,
   0xd7, 0x5a, 0x98, 0x01, 0x82, 0xb1, 0x0a, 0xb7,
   0xd5, 0x4b, 0xfe, 0xd3, 0xc9, 0x64, 0x07, 0x3a,
   0x0e, 0xe1, 0x72, 0xf3, 0xda, 0xa6, 0x23, 0x25,
   0xaf, 0x02, 0x1a, 0x68, 0xf7, 0x07, 0x51, 0x1a]

def hashed1 : List UInt8 :=
  [0x27, 0x71, 0x06, 0x2b, 0x6b, 0x53, 0x6f, 0xe7,
   0xff, 0xbd, 0xda, 0x03, 0x20, 0xc3, 0x82, 0x7b,
   0x03, 0x5d, 0xf1, 0x0d, 0x28, 0x4d, 0xf3, 0xf0,
   0x82, 0x22, 0xf0, 0x4d, 0xbc, 0xa7, 0xa4, 0xc2,
   0x0e, 0xf1, 0x5b, 0xdc, 0x98, 0x8a, 0x22, 0xc7,
   0x20, 0x74, 0x11, 0x37, 0x7c, 0x33, 0xf2, 0xac,
   0x09, 0xb1, 0xe8, 0x6a, 0x04, 0x62, 0x34, 0x28,
   0x37, 0x68, 0xee, 0x7b, 0xa0, 0x3c, 0x0e, 0x9f]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem rfc : digest challenge1 = hashed1 := by decide +kernel

/-- NIST SHA-512 example for a 112-byte input. Each eight-byte
    substring starts one letter later, from "abcdefgh" to "nopqrstu". -/
def two : List UInt8 :=
  (List.range 14).flatMap fun i => (List.range 8).map fun j => (97 + i + j).toUInt8

def result : List UInt8 :=
  [0x8e, 0x95, 0x9b, 0x75, 0xda, 0xe3, 0x13, 0xda,
   0x8c, 0xf4, 0xf7, 0x28, 0x14, 0xfc, 0x14, 0x3f,
   0x8f, 0x77, 0x79, 0xc6, 0xeb, 0x9f, 0x7f, 0xa1,
   0x72, 0x99, 0xae, 0xad, 0xb6, 0x88, 0x90, 0x18,
   0x50, 0x1d, 0x28, 0x9e, 0x49, 0x00, 0xf7, 0xe4,
   0x33, 0x1b, 0x99, 0xde, 0xc4, 0xb5, 0x43, 0x3a,
   0xc7, 0xd3, 0x29, 0xee, 0xb6, 0xdd, 0x26, 0x54,
   0x5e, 0x96, 0xe5, 0x5b, 0x87, 0x4b, 0xe9, 0x09]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem nist : two.length = 112 ∧ (blocks two).length = 2 ∧ digest two = result := by
  decide +kernel

end SoraSwap.MessageHash
