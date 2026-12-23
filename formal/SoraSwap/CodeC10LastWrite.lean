/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10MemoryPort

/-! Reconstruct bytes from newest-first writes. Each byte independently
selects its most recent covering store. An uncovered byte causes the
entire slice to fail. Region and access checks remain with the caller. -/
namespace SoraSwap.CodeC10LastWrite
open CodeC10Bitmap (Byte)
open CodeC10BytePC (Word)
open CodeC10Region (Memory Region Store contains inside ready memory EqualOn)
open CodeC10WordMemory (window load store)

def writer (ws : List Store) (i : Nat) : Option Store :=
  ws.find? fun w => inside w.range i

def lookup (ws : List Store) (i : Nat) : Option Byte := CodeC10Region.last ws i

structure Latest (ws : List Store) (i : Nat) (w : Store) : Prop where
  found : writer ws i = some w
  split : ∃ newer older, ws = newer ++ w :: older ∧ ∀ t ∈ newer, ¬inside t.range i
  hit : inside w.range i
  offset : w.range.start + (i - w.range.start) = i
  bound : i - w.range.start < w.range.stop - w.range.start
  value : lookup ws i = some (w.byteAt (i - w.range.start))
  contents : ∀ m, memory m ws i = w.byteAt (i - w.range.start)

variable {z r : Region} {ws : List Store} {w t : Store} {i j a : Nat}
  {m : Memory} {v : Byte} {bs : List UInt8}

theorem lookup_eq (ws : List Store) (i : Nat) :
    lookup ws i = (writer ws i).map fun w => w.byteAt (i - w.range.start) := by
  unfold lookup writer
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases hit : inside w.range i <;>
      simp only [CodeC10Region.last,List.find?_cons,hit,↓reduceIte,Bool.false_eq_true,
        Option.map_some,ih]

theorem latest_iff : Latest ws i w ↔ writer ws i = some w := by
  refine ⟨Latest.found,fun found => ?_⟩
  obtain ⟨hit,newer,older,eq,none⟩ := List.find?_eq_some_iff_append.mp found
  have value : lookup ws i = some (w.byteAt (i - w.range.start)) := by
    rw [lookup_eq,found]; rfl
  refine ⟨found,⟨newer,older,eq,fun t mem => by simpa using none t mem⟩,
    hit,?_,?_,value,?_⟩
  · simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at hit
    omega
  · simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at hit
    omega
  · intro initial
    unfold lookup at value
    rw [CodeC10Region.contents,value]
    rfl

theorem Latest.unique (one : Latest ws i w) (two : Latest ws i t) : w = t :=
  Option.some.inj (one.found.symm.trans two.found)

theorem origin :
    lookup ws i = some v ↔ ∃ w, Latest ws i w ∧ w.byteAt (i - w.range.start) = v := by
  simp only [lookup_eq,Option.map_eq_some_iff,latest_iff]

theorem latest (ok : ready z ws r) (hit : inside r i) : ∃ w, Latest ws i w := by
  obtain ⟨_,seen,_⟩ := CodeC10Region.noStale ok hit
  obtain ⟨w,last,_⟩ := origin.mp seen
  exact ⟨w,last⟩

/-- The bitmap counts only contained stores. The memory function applies
all writes, so the latest covering store can differ from that witness. -/
def Enclosed (z : Region) (ws : List Store) :=
  ∀ w ∈ ws, ∀ i, inside w.range i → inside z i → contains z w.range

theorem Latest.contained (last : Latest ws i w) (bounded : Enclosed z ws) (hit : inside z i) :
    contains z w.range :=
  bounded _ (List.mem_of_find?_eq_some last.found) _ last.hit hit

theorem Latest.current {entry : Memory} (last : Latest ws i w)
    (eq : EqualOn z m (memory entry ws)) (hit : inside z i) :
    m i = w.byteAt (i - w.range.start) :=
  (eq i hit).trans (last.contents entry)

def bytes (m : Memory) (r : Region) : List UInt8 :=
  (List.range (r.stop - r.start)).map fun j => ⟨m (r.start + j)⟩

def readBytes (m : Memory) (ws : List Store) (r : Region) := bytes (memory m ws) r

def slice (ws : List Store) (r : Region) : Option (List UInt8) :=
  (List.range (r.stop - r.start)).mapM fun j =>
    (lookup ws (r.start + j)).map UInt8.ofBitVec

def word (ws : List Store) (a : Nat) : Option Word :=
  (slice ws (window a)).map fun raw => BitVec.ofNat 64 (NoritoChecksum.read raw)

private theorem collect (xs : List Nat) (f : Nat → Option UInt8) (g : Nat → UInt8) :
    xs.mapM f = some (xs.map g) ↔ ∀ j ∈ xs, f j = some (g j) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.mapM_cons,List.map_cons,List.forall_mem_cons]
    cases f i <;> simp [Option.bind_eq_some_iff,ih]
    exact and_comm

private theorem filled (xs : List Nat) (f : Nat → Option UInt8) :
    (xs.mapM f).isSome ↔ ∀ j ∈ xs, (f j).isSome := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.mapM_cons,List.forall_mem_cons]
    cases f i <;> simp [Option.isSome_bind,ih]

private theorem address (r : Region) (P : Nat → Prop) :
    (∀ j ∈ List.range (r.stop - r.start), P (r.start+j)) ↔ ∀ i, inside r i → P i := by
  simp only [List.mem_range,inside,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro all i mem
    simpa only [Nat.add_sub_of_le mem.1] using all (i - r.start) (by omega)
  · exact fun all j lt => all _ (by omega)

theorem slice_iff :
    slice ws r = some (bytes m r) ↔ ∀ i, inside r i → lookup ws i = some (m i) := by
  rw [slice,bytes,collect,← address]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  cases lookup ws (r.start+j) <;> simp

theorem complete :
    (slice ws r).isSome ↔ ∀ i, inside r i → ∃ w, Latest ws i w := by
  rw [slice,filled,← address]
  simp only [lookup_eq,Option.isSome_map,latest_iff,Option.isSome_iff_exists]

theorem ready_iff (bounded : Enclosed z ws) :
    ready z ws r ↔ contains z r ∧ (slice ws r).isSome := by
  constructor
  · exact fun ok => ⟨(Bool.and_eq_true_iff.mp ok).1,complete.mpr (fun _ => latest ok)⟩
  · rintro ⟨whole,success⟩
    apply (CodeC10Region.complete whole).mpr
    intro i hit
    obtain ⟨w,last⟩ := complete.mp success i hit
    exact ⟨w,List.mem_of_find?_eq_some last.found,
      last.contained bounded (CodeC10FrameAccess.subset whole hit),last.hit⟩

theorem reconstructed (success : (slice ws r).isSome) (m : Memory) :
    slice ws r = some (readBytes m ws r) := by
  apply slice_iff.mpr
  intro i hit
  obtain ⟨w,last⟩ := complete.mp success i hit
  rw [last.contents]
  exact last.value

theorem slice_eq (ok : ready z ws r) (m : Memory) :
    slice ws r = some (readBytes m ws r) :=
  reconstructed (complete.mpr (fun _ => latest ok)) m

theorem atByte (seen : slice ws r = some bs) (lt : j < r.stop - r.start) :
    ∃ w, Latest ws (r.start+j) w ∧
      bs[j]? = some ⟨w.byteAt (r.start+j - w.range.start)⟩ := by
  have filled : (slice ws r).isSome := by simp [seen]
  have hit : inside r (r.start + j) := by
    simp only [inside,Bool.and_eq_true,decide_eq_true_eq]
    omega
  obtain ⟨w,last⟩ := complete.mp filled _ hit
  have eq := Option.some.inj (seen.symm.trans (reconstructed filled (fun _ => 0)))
  refine ⟨w,last,?_⟩
  rw [eq,readBytes,bytes,List.getElem?_map,List.getElem?_eq_getElem (by simpa using lt)]
  simp only [Option.map_some,List.getElem_range,last.contents]

theorem slice_mem {entry : Memory} (ok : ready z ws r)
    (eq : EqualOn z m (memory entry ws)) :
    slice ws r = some (bytes m r) := by
  apply slice_iff.mpr
  intro i hit
  obtain ⟨_,last⟩ := latest ok hit
  rw [last.current eq (CodeC10FrameAccess.subset (Bool.and_eq_true_iff.mp ok).1 hit)]
  exact last.value

theorem word_of (found : slice ws (window a) = some (bytes m (window a))) :
    word ws a = some (load m a) := by
  rw [word,found,Option.map_some]
  simp only [load,bytes,window,CodeC10WordMemory.bytes,Nat.add_sub_cancel_left]

theorem word_eq (ok : ready z ws (window a)) (m : Memory) :
    word ws a = some (load (memory m ws) a) :=
  word_of (slice_eq ok m)

theorem word_mem {entry : Memory} (ok : ready z ws (window a))
    (eq : EqualOn z m (memory entry ws)) :
    word ws a = some (load m a) :=
  word_of (slice_mem ok eq)

theorem word_ready (bounded : Enclosed z ws) :
    ready z ws (window a) ↔ contains z (window a) ∧ (word ws a).isSome := by
  rw [ready_iff bounded,word,Option.isSome_map]

theorem roundtrip (ws : List Store) (a : Nat) (value : Word) :
    word (store a value :: ws) a = some value := by
  have ok : ready (window a) (store a value :: ws) (window a) :=
    CodeC10Region.recorded (by simp [contains,store]) _ rfl _
  rw [word_eq ok (fun _ => 0)]
  exact congrArg some (CodeC10WordMemory.roundtrip (memory (fun _ => 0) ws) a value)

/-- The computed word fixes the entire little-endian slice. This also
rules out a conversion that silently truncates the top byte. -/
theorem word_iff {value : Word} :
    word ws a = some value ↔ slice ws (window a) = some (NoritoChecksum.little 8 value.toNat) := by
  constructor
  · intro seen
    obtain ⟨raw,hit,rfl⟩ := Option.map_eq_some_iff.mp seen
    have filled : (slice ws (window a)).isSome := by simp [hit]
    have eq := Option.some.inj (hit.symm.trans (reconstructed filled (fun _ => 0)))
    have len : raw.length = 8 := by rw [eq]; simp [readBytes,bytes,window]
    obtain ⟨bound,back⟩ := SeedHash.exact_bytes raw.reverse
    rw [List.length_reverse,len] at bound back
    have small : SeedHash.decode raw.reverse < 2^64 := bound
    rw [hit,NoritoChecksum.read,NoritoChecksum.little,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
      back,List.reverse_reverse]
  · intro raw
    rw [word,raw,Option.map_some,NoritoChecksum.roundtrip (by exact value.isLt)]
    simp

theorem atWord {value : Word} (seen : word ws a = some value) (lt : j < 8) :
    ∃ w, Latest ws (a+j) w ∧
      (NoritoChecksum.little 8 value.toNat)[j]? = some ⟨w.byteAt (a+j - w.range.start)⟩ :=
  atByte (word_iff.mp seen) (by simpa [window] using lt)

/-- A patch supplies the missing middle byte and overwrites one
byte on either side, with both edges supplied by earlier fragments. -/
private def fragment (start stop first : Nat) : Store :=
  ⟨⟨start,stop⟩,fun i => BitVec.ofNat 8 (first+i)⟩

private def edges := [fragment 24 28 1,fragment 29 32 6]

theorem gap :
    ready (window 24) edges (window 24) = false ∧ lookup edges 28 = none ∧
    slice edges (window 24) = none ∧ word edges 24 = none := by
  decide +kernel

theorem patched :
    let ws := fragment 27 30 41 :: edges
    ready (window 24) ws (window 24) = true ∧
    slice ws (window 24) = some [1,2,3,41,42,43,7,8] ∧
    word ws 24 = some 0x08072b2a29030201 := by
  decide +kernel

/-- The first store covers byte 24 without being contained in the
tracked region. A prior store still marks this byte initialized. -/
theorem partialOverlap :
    let ws := [fragment 23 25 99,fragment 24 32 1]
    ready (window 24) ws (window 24) = true ∧ lookup ws 24 = some 100 ∧
    slice ws (window 24) = some [100,2,3,4,5,6,7,8] := by
  decide +kernel

end SoraSwap.CodeC10LastWrite
