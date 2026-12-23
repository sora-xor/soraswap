/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SeedHash

/-!
SHA-256 for HTTP body bytes. RFC 6234 §§4.1, 5.1, 6.1 and 6.2.
The relation admits only byte-aligned messages shorter than 2^64 bits.
The model shares the big-endian byte codec and the working state layout
with SHA-512. Its word width, rotation counts, tables and rounds are SHA-256.
-/
namespace SoraSwap.BodyHash
open SeedHash (encode decode word majority State working primes)

def modulus : Nat := 2^32

def parse : Nat → List UInt8 → List Nat
  | 0, _ => []
  | n+1, xs => decode (xs.take 4) :: parse n (xs.drop 4)

def rot (x n : Nat) := ((x >>> n) ||| (x <<< (32-n))) % modulus

def small0 (x : Nat) := rot x 7 ^^^ rot x 18 ^^^ (x >>> 3)
def small1 (x : Nat) := rot x 17 ^^^ rot x 19 ^^^ (x >>> 10)
def big0 (x : Nat) := rot x 2 ^^^ rot x 13 ^^^ rot x 22
def big1 (x : Nat) := rot x 6 ^^^ rot x 11 ^^^ rot x 25
def choose (x y z : Nat) := (x &&& y) ^^^ ((x ^^^ (modulus - 1)) &&& z)

def next (ws : List Nat) (i : Nat) :=
  (small1 (word ws (i-2)) + word ws (i-7) +
    small0 (word ws (i-15)) + word ws (i-16)) % modulus

def extend (ws : List Nat) : Nat → List Nat
  | 0 => ws
  | n+1 =>
    let prev := extend ws n
    prev ++ [next prev (16+n)]

def constants : List Nat :=
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
   0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
   0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
   0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
   0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
   0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
   0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
   0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
   0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
   0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
   0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
   0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
   0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
   0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
   0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
   0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def initial : State :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
   0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

def round (s : State) (k w : Nat) : State :=
  let t1 := (s.h + big1 s.e + choose s.e s.f s.g + k + w) % modulus
  let t2 := (big0 s.a + majority s.a s.b s.c) % modulus
  ⟨(t1 + t2) % modulus, s.a, s.b, s.c, (s.d + t1) % modulus, s.e, s.f, s.g⟩

def Valid (s : State) :=
  s.a < modulus ∧ s.b < modulus ∧ s.c < modulus ∧ s.d < modulus ∧
  s.e < modulus ∧ s.f < modulus ∧ s.g < modulus ∧ s.h < modulus

def count (n : Nat) := (n + 8) / 64 + 1
def zeros (n : Nat) := 63 - ((n + 8) % 64)

def pad (msg : List UInt8) :=
  msg ++ [128] ++ List.replicate (zeros msg.length) 0 ++ encode 8 (8 * msg.length)

def chunks : Nat → List UInt8 → List (List UInt8)
  | 0, _ => []
  | n+1, xs => xs.take 64 :: chunks n (xs.drop 64)

def blocks (msg : List UInt8) := chunks (count msg.length) (pad msg)

def feed (x y : State) : State :=
  ⟨(x.a + y.a) % modulus,(x.b + y.b) % modulus,
   (x.c + y.c) % modulus,(x.d + y.d) % modulus,
   (x.e + y.e) % modulus,(x.f + y.f) % modulus,
   (x.g + y.g) % modulus,(x.h + y.h) % modulus⟩

def schedule (block : List UInt8) := extend (parse 16 block) 48

def run (s : State) (ws : List Nat) :=
  (constants.zip ws).foldl (fun x kw => round x kw.1 kw.2) s

def compress (s : State) (block : List UInt8) := feed s (run s (schedule block))

def process (s : State) (bs : List (List UInt8)) := bs.foldl compress s

def output (s : State) := (working s).flatMap (encode 4)

def digest (msg : List UInt8) := output (process initial (blocks msg))

theorem digest_length (msg : List UInt8) : (digest msg).length = 32 := by
  simp [digest,output,working,SeedHash.encode_length]

theorem aligned (msg : List UInt8) : (pad msg).length = count msg.length * 64 := by
  simp only [pad,List.length_append,List.length_singleton,List.length_replicate,
    SeedHash.encode_length,count,zeros]
  omega

/-- A byte with one high bit, the shortest zero fill to reach the
    56-byte position, then the 64-bit big-endian original bit length. -/
def Padding (msg padded : List UInt8) :=
  ∃ k trailer, k < 64 ∧ trailer.length = 8 ∧ decode trailer = 8 * msg.length ∧
    padded = msg ++ [128] ++ List.replicate k 0 ++ trailer ∧ padded.length % 64 = 0

theorem padding (msg padded : List UInt8) :
    Padding msg padded ↔ msg.length < 2^61 ∧ padded = pad msg := by
  constructor
  · rintro ⟨k,trailer,short,size,bits,rfl,whole⟩
    have roundtrip := SeedHash.exact_bytes trailer
    rw [bits,size] at roundtrip
    simp only [List.length_append,List.length_replicate,List.length_singleton,size] at whole
    have len : k = zeros msg.length := by unfold zeros; omega
    exact ⟨by omega, by rw [pad,len,roundtrip.2]⟩
  · rintro ⟨bound,rfl⟩
    exact ⟨zeros msg.length,encode 8 (8 * msg.length),by unfold zeros; omega,
      SeedHash.encode_length ..,SeedHash.decode_encode (by omega),rfl,
      by rw [aligned,Nat.mul_mod_left]⟩

theorem chunked (n : Nat) (xs : List UInt8) (size : xs.length = n * 64) :
    (chunks n xs).length = n ∧ (chunks n xs).flatten = xs ∧
      ∀ b ∈ chunks n xs, b.length = 64 := by
  induction n generalizing xs with
  | zero =>
    simp at size
    subst xs
    simp [chunks]
  | succ n ih =>
    obtain ⟨num,eq,all⟩ := ih (xs.drop 64) (by rw [List.length_drop]; omega)
    rw [chunks,List.length_cons,num,List.flatten_cons,eq,List.take_append_drop,
      List.forall_mem_cons,List.length_take]
    exact ⟨rfl,rfl,by omega,all⟩

/-- At most 55 final data bytes fit beside the delimiter and trailer.
    The first byte beyond that threshold forces an additional block. -/
theorem block_count (msg : List UInt8) :
    (blocks msg).length = msg.length / 64 + (if msg.length % 64 < 56 then 1 else 2) := by
  rw [blocks,(chunked _ _ (aligned msg)).1,count]
  split <;> omega

theorem assemble {bs : List (List UInt8)} (full : ∀ b ∈ bs, b.length = 64) :
    bs.flatten.length = bs.length * 64 ∧ chunks bs.length bs.flatten = bs := by
  induction bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    rw [List.forall_mem_cons] at full
    obtain ⟨len,exactSplit⟩ := ih full.2
    rw [List.flatten_cons,List.length_append,List.length_cons,len,full.1,chunks,
      ← full.1,List.take_left,List.drop_left,exactSplit,full.1]
    exact ⟨by omega,rfl⟩

def Partition (msg : List UInt8) (bs : List (List UInt8)) :=
  Padding msg bs.flatten ∧ ∀ b ∈ bs, b.length = 64

theorem partition (msg : List UInt8) (bs : List (List UInt8)) :
    Partition msg bs ↔ msg.length < 2^61 ∧ bs = blocks msg := by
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

/-- Each word contributes exactly four bytes in big-endian order,
    with no truncation. This applies to both input blocks and digests. -/
def Encoded (n : Nat) (ws : List Nat) (xs : List UInt8) :=
  ws.length = n ∧ ws.flatMap (encode 4) = xs ∧ ∀ w ∈ ws, w < modulus

theorem decoded {n : Nat} {ws : List Nat} {xs : List UInt8}
    (encoding : Encoded n ws xs) : parse n xs = ws := by
  obtain ⟨rfl,rfl,small⟩ := encoding
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.forall_mem_cons] at small
    have size := SeedHash.encode_length 4 w
    rw [List.length_cons,List.flatMap_cons,parse,List.take_left' size,List.drop_left' size,
      SeedHash.decode_encode small.1,ih small.2]

theorem parsed (n : Nat) (xs : List UInt8) (full : xs.length = n * 4) :
    Encoded n (parse n xs) xs := by
  unfold Encoded
  induction n generalizing xs with
  | zero =>
    simp at full
    subst xs
    simp [parse]
  | succ n ih =>
    have head : (xs.take 4).length = 4 := by rw [List.length_take]; omega
    obtain ⟨size,bytes,words⟩ := ih (xs.drop 4) (by rw [List.length_drop]; omega)
    have h := SeedHash.exact_bytes (xs.take 4)
    rw [head] at h
    rw [parse,List.length_cons,size,List.flatMap_cons,h.2,bytes,List.take_append_drop]
    exact ⟨rfl,rfl, List.forall_mem_cons.mpr ⟨h.1,words⟩⟩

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

/-- Certify the first 32 fractional bits of the square and cube roots
    of successive primes by exact inequalities on integers. -/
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
    primes.length = 80 ∧ constants.length = 64 ∧ (working initial).length = 8 ∧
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

/-- Per-block working words start with the previous chaining value. -/
structure Trace (s : State) (ws : List Nat) (states : Nat → State) : Prop where
  start : states 0 = s
  step : ∀ i < 64, states (i+1) = round (states i) (word constants i) (word ws i)

def partialRun (s : State) (ws : List Nat) (t : Nat) :=
  ((constants.zip ws).take t).foldl (fun x kw => round x kw.1 kw.2) s

theorem rounds (s : State) {ws : List Nat} (len : ws.length = 64) :
    Trace s ws (partialRun s ws) ∧ partialRun s ws 64 = run s ws := by
  have k := tables.2.1
  have size : (constants.zip ws).length = 64 := by simp [k,len]
  refine ⟨⟨rfl,?_⟩,?_⟩
  · intro i hi
    have step := List.take_succ_eq_append_getElem (l := constants.zip ws) (i := i) (by omega)
    rw [partialRun,step,List.foldl_append,List.getElem_zip,word,word,
      List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)]
    rfl
  · rw [partialRun,List.take_of_length_le (Nat.le_of_eq size)]; rfl

theorem round_unique {s : State} {ws : List Nat} {left right : Nat → State}
    (one : Trace s ws left) (two : Trace s ws right) (t : Nat) (bound : t ≤ 64) :
    left t = right t := by
  induction t with
  | zero => exact one.start.trans two.start.symm
  | succ t ih => rw [one.step t bound,two.step t bound,ih (by omega)]

theorem in_range {s : State} {ws : List Nat} {states : Nat → State}
    (start : Valid s) (steps : Trace s ws states) (t : Nat) (bound : t ≤ 64) :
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
  ∃ base ws states, Encoded 16 base block ∧ ws.length = 64 ∧ Expanded base ws ∧
    Trace s ws states ∧ (∀ i ≤ 64, Valid (states i)) ∧ z = feed s (states 64)

theorem step {s z : State} {block : List UInt8} (start : Valid s)
    (size : block.length = 64) : Step s block z ↔ z = compress s block := by
  have base := parsed 16 block size
  have computation : (schedule block).length = 64 ∧
      Expanded (parse 16 block) (schedule block) := extended base.1 base.2.2 48
  obtain ⟨runSteps,last⟩ := rounds s computation.1
  constructor
  · rintro ⟨input,ws,states,source,len,expanded,steps,_,rfl⟩
    rw [← decoded source] at expanded
    have eq := unique expanded computation.2 (len.trans computation.1.symm)
    subst ws
    rw [compress,← last,round_unique runSteps steps 64 (by decide)]
  · rintro rfl
    exact ⟨_,_,_,base,computation.1,computation.2,runSteps,in_range start runSteps,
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
    (full : ∀ b ∈ bs, b.length = 64) :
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

theorem bounded {s : State} (start : Valid s) (bs : List (List UInt8)) :
    Valid (process s bs) := by
  induction bs generalizing s with
  | nil => exact start
  | cons b bs ih =>
    rw [process,List.foldl_cons]
    apply ih (s := compress s b)
    rw [compress]
    exact fed _ _

theorem serialized {s : State} (valid : Valid s) : Encoded 8 (working s) (output s) := by
  refine ⟨rfl,rfl,?_⟩
  simpa only [Valid,working,List.forall_mem_cons,List.not_mem_nil,false_implies,
    forall_const,and_true] using valid

/-- The witnesses specify a partition of the padded message, all
    intermediate schedules and states, and the final eight words. -/
def Conforms (msg bytes : List UInt8) :=
  ∃ bs z, Partition msg bs ∧ Chain initial bs z ∧ Encoded 8 (working z) bytes

theorem exact (msg bytes : List UInt8) :
    Conforms msg bytes ↔ msg.length < 2^61 ∧ digest msg = bytes := by
  have start : Valid initial := by unfold Valid; decide +kernel
  constructor
  · rintro ⟨bs,z,parts,trace,encoded⟩
    obtain ⟨bound,rfl⟩ := (partition _ _).mp parts
    rw [digest,← (chain start parts.2).mp trace]
    exact ⟨bound,encoded.2.1⟩
  · rintro ⟨bound,rfl⟩
    have parts := (partition msg (blocks msg)).mpr ⟨bound,rfl⟩
    exact ⟨_,_,parts,(chain start parts.2).mpr rfl,serialized (bounded start _)⟩

theorem conforms (msg bytes : List UInt8) (bound : msg.length < 2^61) :
    Conforms msg bytes ↔ digest msg = bytes := by
  rw [exact,and_iff_right bound]

theorem determined {msg x y : List UInt8} (a : Conforms msg x) (b : Conforms msg y) : x = y :=
  ((exact _ _).mp a).2.symm.trans ((exact _ _).mp b).2

/-! Public test inputs. The second RFC 6234 SHA-256 test uses 14 consecutive
    four-byte substrings starting with "abcd" and ending with "nopq". -/
def two : List UInt8 :=
  (List.range 14).flatMap fun i => (List.range 4).map fun j => (97 + i + j).toUInt8

def emptyHash : List UInt8 :=
  [0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14,
   0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24,
   0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c,
   0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55]

def abcHash : List UInt8 :=
  [0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea,
   0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
   0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c,
   0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad]

def twoHash : List UInt8 :=
  [0x24, 0x8d, 0x6a, 0x61, 0xd2, 0x06, 0x38, 0xb8,
   0xe5, 0xc0, 0x26, 0x93, 0x0c, 0x3e, 0x60, 0x39,
   0xa3, 0x3c, 0xe4, 0x59, 0x64, 0xff, 0x21, 0x67,
   0xf6, 0xec, 0xed, 0xd4, 0x19, 0xdb, 0x06, 0xc1]

set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

theorem empty : digest [] = emptyHash := by decide +kernel

theorem abc : digest [0x61,0x62,0x63] = abcHash := by decide +kernel

theorem multi : two.length = 56 ∧ (blocks two).length = 2 ∧ digest two = twoHash := by
  decide +kernel

theorem boundaries :
    (blocks (two.take 55)).length = 1 ∧ zeros 55 = 0 ∧
    (blocks two).length = 2 ∧ zeros 56 = 63 ∧
    (blocks (List.replicate 63 0)).length = 2 ∧ zeros 63 = 56 ∧
    (blocks (List.replicate 64 0)).length = 2 ∧ zeros 64 = 55 ∧
    (blocks (List.replicate 119 0)).length = 2 ∧ zeros 119 = 0 ∧
    (blocks (List.replicate 120 0)).length = 3 ∧ zeros 120 = 63 := by
  decide +kernel

end SoraSwap.BodyHash
