/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Bitmap

/-! Successful writes are listed newest first. A read out of a newly
allocated region is independent of prior contents precisely at initialized
bytes. Values written by this frame can themselves be private. -/
namespace SoraSwap.CodeC10Region
open CodeC10Bitmap (Byte Bits marked)

structure Region where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

def region (address bytes : Nat) : Option Region :=
  if address + bytes < 2^64 then some ⟨address,address + bytes⟩ else none

def table (address words : Nat) : Option Region :=
  if words ≤ 8192 ∧ (words ≠ 0 ∨ address = 0) ∧ address % 8 = 0
  then region address (words * 8) else none

def contains (z r : Region) : Bool := z.start ≤ r.start && r.stop ≤ z.stop
def overlaps (a b : Region) : Bool := a.start < b.stop && b.start < a.stop
def inside (r : Region) (i : Nat) : Bool := r.start ≤ i && i < r.stop

structure Store where
  range : Region
  byteAt : Nat → Byte

abbrev Memory := Nat → Byte

def bits (z : Region) : List Store → Bits
  | [] => CodeC10Bitmap.empty
  | w::ws =>
    let before := bits z ws
    if contains z w.range then
      CodeC10Bitmap.write before (w.range.start - z.start) (w.range.stop - z.start)
    else before

def ready (z : Region) (ws : List Store) (r : Region) :=
  contains z r && CodeC10Bitmap.initialized (bits z ws) (r.start-z.start) (r.stop-z.start)

def last : List Store → Nat → Option Byte
  | [],_ => none
  | w::ws,i => if inside w.range i then some (w.byteAt (i - w.range.start)) else last ws i

def memory (initial : Memory) : List Store → Memory
  | [] => initial
  | w::ws => fun i => if inside w.range i then w.byteAt (i - w.range.start) else memory initial ws i

def Written (z : Region) (ws : List Store) (i : Nat) :=
  ∃ w ∈ ws, contains z w.range ∧ inside w.range i

variable {z r q : Region} {ws : List Store} {i a n : Nat}

theorem extent (ok : table a n = some r) :
    r.start = a ∧ r.stop = a + n * 8 ∧ r.stop < 2^64 ∧ a % 8 = 0 ∧ n ≤ 8192 ∧
    (n = 0 → a = 0) := by
  unfold table region at ok
  split at ok
  · split at ok
    · cases Option.some.inj ok
      exact ⟨rfl,rfl,by omega,by omega,by omega,by omega⟩
    · contradiction
  · contradiction

theorem offset (contained : contains z r) (start : z.start ≤ i) :
    (r.start - z.start ≤ i - z.start ∧ i - z.start < r.stop - z.start) ↔ inside r i := by
  simp only [contains,inside,Bool.and_eq_true,decide_eq_true_eq] at *
  omega

theorem initialized (start : z.start ≤ i) :
    marked (bits z ws) (i - z.start) ↔ Written z ws i := by
  induction ws with
  | nil => simp [bits,CodeC10Bitmap.fresh,Written]
  | cons w ws ih =>
    by_cases whole : contains z w.range
    · simp only [bits,ite_eq_left whole,CodeC10Bitmap.recorded,offset whole start,ih,
        Written,List.mem_cons,or_and_right,exists_or,exists_eq_left]
      simp only [whole,true_and,or_comm]
    · simp only [bits,↓reduceIte,Bool.false_eq_true,ih,Written,List.mem_cons,or_and_right,
        exists_or,exists_eq_left,whole,false_and,false_or]

theorem complete (whole : contains z r) :
    ready z ws r ↔ ∀ i, inside r i → Written z ws i := by
  rw [ready,Bool.and_eq_true,CodeC10Bitmap.ready]
  have bounds := whole
  simp only [contains,Bool.and_eq_true,decide_eq_true_eq] at bounds
  constructor
  · intro ok i mem
    have start : z.start ≤ i := by
      simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at mem
      omega
    have h := (offset whole start).mpr mem
    exact (initialized start).mp (ok.2 _ h.1 h.2)
  · intro ok
    refine ⟨whole,?_⟩
    intro k lo hi
    have start := Nat.le_add_right z.start k
    have written := ok _ ((offset whole start).mp (by omega))
    simpa only [Nat.add_sub_cancel_left] using (initialized start).mpr written

theorem source (h : Written z ws i) : ∃ value, last ws i = some value := by
  induction ws with
  | nil => simp [Written] at h
  | cons w ws ih =>
    rw [last]
    split
    · exact ⟨_,rfl⟩
    · rename_i no
      obtain ⟨a,mem,contained,hit⟩ := h
      rcases List.mem_cons.mp mem with rfl|tail
      · contradiction
      · exact ih ⟨a,tail,contained,hit⟩

theorem contents (m : Memory) (ws : List Store) (i : Nat) :
    memory m ws i = (last ws i).getD (m i) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [memory,last]
    split
    · rfl
    · exact ih

theorem noStale (ok : ready z ws r) (mem : inside r i) :
    ∃ v, last ws i = some v ∧ ∀ m, memory m ws i = v := by
  have whole := (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨v,hit⟩ := source ((complete whole).mp ok i mem)
  exact ⟨v,hit,fun m => by rw [contents,hit]; rfl⟩

def EqualOn (r : Region) (l h : Memory) := ∀ i, inside r i → l i = h i

theorem disclosure {s : Region} {ys : List Store} (left : ready z ws r)
    (right : ready s ys r) (m n : Memory) :
    EqualOn r (memory m ws) (memory n ys) ↔ ∀ i, inside r i → last ws i = last ys i := by
  constructor
  · intro same i mem
    obtain ⟨x,a,b⟩ := noStale left mem
    obtain ⟨y,c,d⟩ := noStale right mem
    rw [a,c,(b m).symm,(d n).symm,same i mem]
  · intro same i mem
    obtain ⟨x,a,b⟩ := noStale left mem
    rw [b m,contents,← same i mem,a]
    rfl

theorem independent (ok : ready z ws r) (m n : Memory) :
    EqualOn r (memory m ws) (memory n ws) :=
  (disclosure ok ok m n).mpr fun _ _ => rfl

theorem recorded (whole : contains z r) (w : Store) (same : w.range = r) (ws : List Store) :
    ready z (w::ws) r := by
  apply (complete whole).mpr
  intro i hit
  exact ⟨w,List.mem_cons_self,same.symm ▸ whole,same.symm ▸ hit⟩

end SoraSwap.CodeC10Region
