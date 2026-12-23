/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeHeader
import SoraSwap.NoritoChecksum

/-!
Project C10 ABI-v1 production contracts with a CNTR and a nonempty
literal table. Use only the generic compact field, row and literal
readers from CodeHeader. The fixed header ends immediately after byte
47. All section offsets below are zero-based byte offsets.
-/
namespace SoraSwap.CodeC10Header

export CodeHeader (Header bytes value part next skip alpha chars entry rows literals)

def abi : Nat := 0xa52cd7dc434751335eeb25ada748d2d3dc898b673f7f0721ef5ecad8534f7053

/-- NRT0, version, EmbeddedContractInterfaceV1 schema, no compression. -/
def frame : Nat := 0x00872340a7dedab2cbd9687d1914c4784200003054524e

def mode (h : Header) := part h.raw 6 1
def cycles (h : Header) := part h.raw 7 8
def length (h : Header) := part h.raw 79 8
def directory (h : Header) := 96 + length h
def body (h : Header) : Header := ⟨length h,part h.raw 96 (length h)⟩

/-- A nonzero trace bound is required exactly for ZK mode. -/
def fixed (h : Header) :=
  part h.raw 0 6 == 0x0101004d5649 &&
  ((mode h == 0 && cycles h == 0) || (mode h == 1 && cycles h != 0)) &&
  part h.raw 15 1 == 1 && part h.raw 16 32 == abi

def envelope (h : Header) :=
  part h.raw 48 4 == 0x52544e43 && part h.raw 56 23 == frame && part h.raw 95 1 == 2 &&
  part h.raw 52 4 == 40 + length h && directory h + 16 ≤ h.size

def octets : Nat → Nat → List UInt8
  | 0, _ => []
  | n+1, v => v.toUInt8 :: octets n (v >>> 8)

/- The packed table speeds up kernel checking of long CNTR sections.
Each of its 256 entries is checked against the bit-by-bit register. -/
open NoritoChecksum (W bits advance)

def residues :=
  (List.range 256).foldr (fun i t =>
    (bits (BitVec.ofNat 64 i) 8).toNat + (t <<< 64)) (0 : Nat)

set_option maxHeartbeats 3000000 in
theorem residue (i : Nat) (bound : i < 256) :
    part residues (8*i) 8 = (bits (BitVec.ofNat 64 i) 8).toNat := by
  have all : (List.range 256).all (fun n =>
      part residues (8*n) 8 == (bits (BitVec.ofNat 64 n) 8).toNat) = true := by decide +kernel
  exact eq_of_beq (List.all_eq_true.mp all i (List.mem_range.mpr bound))

theorem shifted (x y : W) (n : Nat) (zero : ∀ i < n, y.getLsbD i = false) :
    bits (x ^^^ y) n = bits x n ^^^ (y >>> n) := by
  induction n with
  | zero => simp [bits]
  | succ n ih =>
    rw [bits,bits,ih (fun i h => zero i (by omega))]
    have bit : (y >>> n).getLsbD 0 = false := by
      rw [BitVec.getLsbD_ushiftRight,Nat.add_zero,zero n (by omega)]
    have shift : (bits x n ^^^ (y >>> n)) >>> 1 =
        (bits x n >>> 1) ^^^ (y >>> (n+1)) := by
      simp only [BitVec.toNat_eq,BitVec.toNat_ushiftRight,BitVec.toNat_xor,
        Nat.shiftRight_xor_distrib,Nat.shiftRight_add]
    simp only [advance,BitVec.getLsbD_xor,bit,Bool.xor_false,shift]
    split
    · rw [BitVec.xor_assoc,BitVec.xor_assoc,BitVec.xor_comm (y >>> (n+1))]
    · rfl

theorem update (x : W) :
    part residues (8*(x.toNat % 256)) 8 ^^^ (x.toNat >>> 8) = (bits x 8).toNat := by
  let low := BitVec.ofNat 64 (x.toNat % 2^8)
  have lo (i : Nat) : low.getLsbD i = (decide (i < 8) && x.getLsbD i) := by
    rw [show low = BitVec.ofNat 64 (x.toNat % 2^8) from rfl,BitVec.getLsbD_ofNat,
      Nat.testBit_mod_two_pow]
    by_cases h : i < 8
    · simp [h,show i < 64 by omega]; rfl
    · simp [h]
  have zero : ∀ i < 8, (x ^^^ low).getLsbD i = false := by
    intro i h
    simp [BitVec.getLsbD_xor,lo,h]
  have hi : (x ^^^ low) >>> 8 = x >>> 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_xor,lo,show ¬ (8 + i < 8) by omega]
  have eq : low ^^^ (x ^^^ low) = x := by
    simp [BitVec.xor_comm x,← BitVec.xor_assoc]
  have step := shifted low (x ^^^ low) 8 zero
  rw [eq,hi] at step
  rw [residue _ (Nat.mod_lt _ (by decide)),step,BitVec.toNat_xor,BitVec.toNat_ushiftRight]

def fold : Nat → Nat → Nat → Nat
  | 0, _, r => r
  | n+1, v, r =>
    let x := r ^^^ (v % 256)
    fold n (v >>> 8) (part residues (8*(x % 256)) 8 ^^^ (x >>> 8))

theorem folded (n v : Nat) (r : W) :
    fold n v r.toNat = ((octets n v).foldl NoritoChecksum.step r).toNat := by
  induction n generalizing v r with
  | zero => rfl
  | succ n ih =>
    let x : W := r ^^^ BitVec.ofNat 64 v.toUInt8.toNat
    have next : x.toNat = r.toNat ^^^ (v % 256) := by
      have small : v.toUInt8.toNat < 2 ^ 64 :=
        Nat.lt_trans v.toUInt8.toNat_lt (by decide)
      rw [show x = r ^^^ BitVec.ofNat 64 v.toUInt8.toNat from rfl,BitVec.toNat_xor,
        BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
      rfl
    rw [fold,octets,List.foldl_cons,← next,update]
    exact ih (v >>> 8) (bits x 8)

def checksum (h : Header) :=
  part h.raw 87 8 == fold (length h) (body h).raw NoritoChecksum.mask.toNat ^^^ NoritoChecksum.mask.toNat

theorem checksum_eq (h : Header) : checksum h =
    (part h.raw 87 8 == (NoritoChecksum.crc (octets (length h) (body h).raw)).toNat) := by
  rw [checksum,folded,NoritoChecksum.crc,BitVec.toNat_xor]

/-- Match the embedded ABI and feature word before interpreting entry PCs. -/
def interface (b : Header) : Option (Header × Header × Header) := do
  let (hash,rest) ← next (← skip 2 b)
  let (features,rest) ← next rest
  let (vector,rest) ← next (← skip 4 rest)
  guard ((← skip 5 rest).size == 0 && vector.size ≥ 8)
  return (hash,features,vector)

def methods (h : Header) : Option (List (String × Nat)) := do
  let (hash,features,vector) ← interface (body h)
  guard (hash.size == 32 && hash.raw == abi && features.size == 8 && features.raw == mode h)
  let count := part vector.raw 0 8
  guard (0 < count ∧ count ≤ vector.size - 8)
  rows count ⟨vector.size - 8,vector.raw >>> 64⟩

/-- The final padding aligns the stream relative to the fixed header.
The Python checker also validates each pointer payload's digest. -/
def table (h : Header) : Bool :=
  let d := directory h
  let count := part h.raw (d + 4) 4
  let pad := part h.raw (d + 8) 4
  let size := part h.raw (d + 12) 4
  let stop := d + 16 + 8 * count + size
  part h.raw d 4 == 0x424c544c &&
    decide (0 < count ∧ count ≤ 65536 ∧ pad ≤ 3) &&
    stop + pad == h.size && (h.size - 48) % 4 == 0 && part h.raw stop pad == 0 &&
    literals (h.raw >>> (8 * d)) (stop - d) count 16 (16 + 8 * count)

def valid (h : Header) :=
  decide (96 ≤ h.size ∧ h.size ≤ 48 + 1048576) && h.raw >>> (8 * h.size) == 0 &&
    fixed h && envelope h && table h && checksum h

def decode (h : Header) : Option (List (String × Nat)) :=
  if valid h then methods h else none

def entries (h : Header) : List (String × Nat) := (decode h).getD []

def check (h : Header) : Bool :=
  let xs := entries h
  !xs.isEmpty && decide (xs.map Prod.fst).Nodup && decide (xs.map Prod.snd).Nodup

theorem checked {h : Header} (ok : check h = true) :
    decode h = some (entries h) ∧ entries h ≠ [] ∧
    ((entries h).map Prod.fst).Nodup ∧ ((entries h).map Prod.snd).Nodup := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
  refine ⟨?_,?_,ok.1.2,ok.2⟩
  · cases r : decode h with
    | none => simp [entries,r] at ok
    | some xs => simp [entries,r]
  · intro empty
    simp [empty] at ok

theorem admitted {h : Header} (ok : check h = true) :
    valid h = true ∧ methods h = some (entries h) := by
  have success := (checked ok).1
  unfold decode at success
  split at success
  · exact ⟨by assumption,success⟩
  · contradiction

theorem profile {h : Header} (ok : check h = true) :
    part h.raw 0 6 = 0x0101004d5649 ∧
    ((mode h = 0 ∧ cycles h = 0) ∨ (mode h = 1 ∧ cycles h ≠ 0)) ∧
    part h.raw 15 1 = 1 ∧ part h.raw 16 32 = abi ∧
    ∃ hash features vector, interface (body h) = some (hash,features,vector) ∧
      hash.size = 32 ∧ hash.raw = part h.raw 16 32 ∧
      features.size = 8 ∧ features.raw = mode h := by
  obtain ⟨validHeader,read⟩ := admitted ok
  simp only [valid,fixed,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at validHeader
  obtain ⟨⟨⟨⟨_,⟨⟨⟨magic,policy⟩,version⟩,target⟩⟩,_⟩,_⟩,_⟩ := validHeader
  obtain ⟨⟨hash,features,vector⟩,found,more⟩ := Option.bind_eq_some_iff.mp read
  simp only [guard,Option.bind_eq_bind] at more
  split at more <;> try contradiction
  rename_i same
  simp only [Bool.and_eq_true,beq_iff_eq] at same
  exact ⟨magic,policy,version,target,hash,features,vector,found,same.1.1.1,
    same.1.1.2.trans target.symm,same.1.2,same.2⟩

theorem integrity {h : Header} (ok : check h = true) :
    96 ≤ h.size ∧ h.size ≤ 48 + 1048576 ∧ h.raw >>> (8 * h.size) = 0 ∧
    envelope h = true ∧ table h = true ∧
    ∃ z, NoritoChecksum.Run NoritoChecksum.mask (octets (length h) (body h).raw) z ∧
      part h.raw 87 8 = (z ^^^ NoritoChecksum.mask).toNat := by
  have validHeader := (admitted ok).1
  simp only [valid,checksum_eq,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at validHeader
  obtain ⟨⟨⟨⟨⟨⟨lo,hi⟩,size⟩,_⟩,bounds⟩,padding⟩,crc⟩ := validHeader
  exact ⟨lo,hi,size,bounds,padding,_,NoritoChecksum.run.mpr rfl,crc⟩

/-- Check the supplied file extent as well as the header. -/
def fits (h : Header) (size : Nat) :=
  check h && decide (h.size ≤ size ∧ size ≤ 48 + 1048576) &&
  (size - h.size) % 4 == 0 && (entries h).all (fun row => decide (row.2 < size - h.size))

theorem extent {h : Header} {size : Nat} (ok : fits h size = true) :
    check h = true ∧ h.size ≤ size ∧ size ≤ 48 + 1048576 ∧ (size - h.size) % 4 = 0 ∧
    ∀ row ∈ entries h, row.2 < size - h.size := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at ok
  exact ⟨ok.1.1.1,ok.1.1.2.1,ok.1.1.2.2,ok.1.2,ok.2⟩

theorem aligned_entry {s : Header} {r : String × Nat} (ok : entry s = some r) : r.2 % 4 = 0 := by
  simp only [CodeHeader.entry,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,valid,same⟩ := ok
  simp only [guard] at valid
  split at valid
  · rename_i aligned
    simp only [Bool.and_eq_true,beq_iff_eq] at aligned
    cases same
    exact aligned.2
  · contradiction

theorem aligned_rows {n : Nat} {s : Header} {rs : List (String × Nat)}
    (ok : rows n s = some rs) : ∀ r ∈ rs, r.2 % 4 = 0 := by
  induction n generalizing s rs with
  | zero =>
    rw [CodeHeader.rows] at ok
    split at ok <;> simp_all
  | succ n ih =>
    simp only [CodeHeader.rows,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,head,_,tail,same⟩ := ok
    cases same
    exact List.forall_mem_cons.mpr ⟨aligned_entry head,ih tail⟩

theorem aligned {h : Header} (ok : check h = true) : ∀ r ∈ entries h, r.2 % 4 = 0 := by
  have read := (admitted ok).2
  simp only [methods,Option.bind_eq_bind,Option.bind_eq_some_iff] at read
  obtain ⟨_,_,_,_,_,_,rest⟩ := read
  exact aligned_rows rest

/-- A public PC selects a complete aligned word relative to the code. -/
theorem entry_extent {h : Header} {size : Nat} (ok : fits h size = true) :
    ∀ r ∈ entries h, r.2 % 4 = 0 ∧ h.size + r.2 + 4 ≤ size := by
  obtain ⟨validHeader,_,_,_,bound⟩ := extent ok
  intro r member
  have multiple := aligned validHeader r member
  have below := bound r member
  exact ⟨multiple,by omega⟩

end SoraSwap.CodeC10Header
