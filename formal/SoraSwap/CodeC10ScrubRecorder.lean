/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ScrubWalk

/-! One locked diagnostic recorder during private cleanup. Raw rows
contain the original private byte. Their coordinates can be compared
independently of that byte. All ranges share one preflight. -/
namespace SoraSwap.CodeC10ScrubRecorder
open CodeC10Region (Region Memory)
open CodeC10Bitmap (Byte)
open CodeC10ScrubRanges (Canonical Covered)
open CodeC10ScrubWalk (visit exactOrder)

structure Stamp where
  step : Nat
  ordinal : Nat
  offset : Nat
  address : Nat
  deriving DecidableEq, Repr

/-- PrivateReset rows only. The tag on the post-state is public. -/
structure Row where
  stamp : Stamp
  old : Byte
  after : Byte
  deriving DecidableEq, Repr

structure Log where
  started : Bool
  capacity : Nat
  step : Nat
  ordinal : Nat
  rows : List Row
  deriving DecidableEq, Repr

def width (r : Region) := r.stop - r.start

def total (xs : List Region) := (xs.map width).sum

def addresses (step access : Nat) (r : Region) :=
  (List.range (width r)).map (fun i => Stamp.mk step access i (r.start+i))

def stamps (step : Nat) : Nat → List Region → List Stamp
  | _,[] => []
  | access,r::xs => addresses step access r ++ stamps step (access+1) xs

def row (m : Memory) (s : Stamp) := Row.mk s (m s.address) 0

def append (d : Log) (m : Memory) (xs : List Region) : Log :=
  {d with rows := d.rows ++ ((stamps d.step d.ordinal xs).map (row m)),
          ordinal := d.ordinal + xs.length}

def valid (size : Nat) (r : Region) :=
  r.start ≤ r.stop ∧ r.stop ≤ size ∧ r.stop < 2^64 ∧ width r < 2^32

instance (size : Nat) (r : Region) : Decidable (valid size r) := by
  unfold valid
  infer_instance

/-- Each checked addition takes place before recording any rows.
The backing image uses 64-bit indices. -/
def measure (size : Nat) : Nat → Nat → List Region → Option (Nat × Nat)
  | bytes,count,[] => some (bytes,count)
  | bytes,count,r::xs =>
    if valid size r ∧ bytes + width r < 2^64 ∧ count+1 < 2^64 then
      measure size (bytes + width r) (count+1) xs
    else none

def prepare (d : Log) (size : Nat) (xs : List Region) : Option (Nat × Nat) := do
  guard d.started
  let (bytes,count) ← measure size 0 0 (visit xs)
  guard (bytes ≤ d.capacity - d.rows.length ∧ d.ordinal + count < 2^64)
  return (bytes,d.ordinal+count)

def record (d : Log) (size : Nat) (xs : List Region) (m : Memory) : Option Log := do
  let (_,next) ← prepare d size xs
  let log := append d m (visit xs)
  return {log with ordinal := next}

def Ready (d : Log) (size : Nat) (xs : List Region) :=
  d.started ∧ (∀ r ∈ xs, valid size r) ∧ total xs < 2^64 ∧
    total xs ≤ d.capacity - d.rows.length ∧ d.ordinal + xs.length < 2^64

variable {d e : Log} {m l : Memory} {size step n i b c : Nat}
  {xs : List Region} {s t : Stamp} {r : Region}

theorem measured (hb : b < 2^64) (hc : c < 2^64) :
    measure size b c xs = some (i,n) ↔
    (∀ r ∈ xs, valid size r) ∧ b + total xs < 2^64 ∧
      c + xs.length < 2^64 ∧ i = b + total xs ∧ n = c + xs.length := by
  induction xs generalizing b c with
  | nil => simp [measure,total,hb,hc,eq_comm]
  | cons a xs ih =>
    have add : total (a::xs) = width a + total xs := by simp [total]
    simp only [measure,add,List.length_cons,List.forall_mem_cons]
    split
    · rename_i fit
      rw [ih fit.2.1 fit.2.2]
      simp only [fit.1,true_and]
      constructor <;> rintro ⟨all,_,_,_,_⟩ <;> exact ⟨all,by omega⟩
    · rename_i bad
      exact iff_of_false (by simp) (fun h => bad ⟨h.1.1,by omega⟩)

theorem prepared (h : Canonical xs) :
    prepare d size xs = some (b,c) ↔ Ready d size xs ∧ b = total xs ∧ c = d.ordinal+xs.length := by
  simp only [prepare,bind,pure,Option.bind_eq_some_iff,Prod.exists,exactOrder h,
    measured (by decide : 0 < 2^64) (by decide : 0 < 2^64),Nat.zero_add]
  constructor
  · rintro ⟨_,start,bytes,count,⟨ok,small,_,rfl,rfl⟩,_,fit,eq⟩
    simp [guard] at start fit eq
    exact ⟨⟨start,ok,small,fit⟩,eq.1.symm,eq.2.symm⟩
  · rintro ⟨⟨start,ok,small,room,limit⟩,rfl,rfl⟩
    exact ⟨(),by simp [guard,start],_,_,⟨ok,small,by omega,rfl,rfl⟩,(),
      by simp [guard,room,limit],rfl⟩

theorem recorded (h : Canonical xs) :
    record d size xs m = some e ↔ Ready d size xs ∧ e = append d m xs := by
  simp only [record,bind,pure,Option.bind_eq_some_iff,Prod.exists,prepared h,exactOrder h,Option.some.injEq]
  constructor
  · rintro ⟨_,_,⟨ok,rfl,rfl⟩,rfl⟩
    exact ⟨ok,rfl⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨_,_,⟨ok,rfl,rfl⟩,rfl⟩

theorem count (step n : Nat) (xs : List Region) :
    (stamps step n xs).length = total xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons r xs ih => simp [stamps,addresses,ih,total]

theorem credit (h : Canonical xs) (room : d.rows.length ≤ d.capacity)
    (go : record d size xs m = some e) :
    e.rows.length = d.rows.length + total xs ∧ e.rows.length ≤ d.capacity ∧
    e.ordinal = d.ordinal + xs.length ∧ e.ordinal < 2^64 := by
  obtain ⟨⟨_,_,_,enough,last⟩,rfl⟩ := (recorded h).mp go
  simp only [append,List.length_append,List.length_map,count]
  exact ⟨trivial,by omega,trivial,last⟩

theorem emitted :
    s ∈ stamps step n xs ↔
    ∃ j r, xs[j]? = some r ∧ s.step = step ∧ s.ordinal = n+j ∧
      s.offset < width r ∧ s.address = r.start+s.offset := by
  induction xs generalizing n with
  | nil => simp [stamps]
  | cons a xs ih =>
    simp only [stamps,List.mem_append,ih,addresses,List.mem_map,List.mem_range]
    constructor
    · rintro (⟨k,ok,rfl⟩ | ⟨j,r,mem,x,y,z,eq⟩)
      · exact ⟨0,a,rfl,rfl,rfl,ok,rfl⟩
      · exact ⟨j+1,r,mem,x,by omega,z,eq⟩
    · rintro ⟨j,r,mem,x,y,z,eq⟩
      cases j with
      | zero =>
        cases Option.some.inj mem
        exact .inl ⟨s.offset,z,by cases s; simp_all⟩
      | succ j => exact .inr ⟨j,r,mem,x,by omega,z,eq⟩

theorem addressed (step n : Nat) :
    Covered xs i ↔ ∃ s ∈ stamps step n xs, s.address = i := by
  constructor
  · rintro ⟨r,mem,lo,hi⟩
    obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp mem
    refine ⟨⟨step,n+j,i-r.start,i⟩,emitted.mpr ⟨j,r,get,rfl,rfl,?_,?_⟩,rfl⟩ <;>
      dsimp [width] <;> omega
  · rintro ⟨s,mem,rfl⟩
    obtain ⟨_,r,get,_,_,lt,addr⟩ := emitted.mp mem
    unfold width at lt
    exact ⟨r,List.mem_of_getElem? get,by omega⟩

theorem secretRow (h : Canonical xs) (go : record d size xs m = some e) :
    Covered xs i ↔ ∃ z ∈ e.rows.drop d.rows.length,
      z.stamp.address = i ∧ z.old = m i ∧ z.after = 0 := by
  obtain ⟨_,rfl⟩ := (recorded h).mp go
  simp only [append,List.drop_left,List.mem_map]
  rw [addressed d.step d.ordinal]
  constructor
  · rintro ⟨a,hit,rfl⟩
    exact ⟨_,⟨a,hit,rfl⟩,rfl,rfl,rfl⟩
  · rintro ⟨_,⟨a,hit,rfl⟩,eq,_⟩
    exact ⟨a,hit,eq⟩

theorem fields (h : Canonical xs) (go : record d size xs m = some e)
    {z : Row} (hit : z ∈ e.rows.drop d.rows.length) :
    z.stamp.step = d.step ∧ d.ordinal ≤ z.stamp.ordinal ∧ z.stamp.ordinal < e.ordinal ∧
    z.stamp.offset < 2^32 ∧ z.stamp.address < size ∧
    Covered xs z.stamp.address ∧ z.old = m z.stamp.address ∧ z.after = 0 := by
  obtain ⟨⟨_,sizes,_⟩,rfl⟩ := (recorded h).mp go
  simp only [append,List.drop_left,List.mem_map] at hit
  obtain ⟨a,mem,rfl⟩ := hit
  obtain ⟨j,r,get,time,idx,lt,addr⟩ := emitted.mp mem
  have cond := sizes r (List.mem_of_getElem? get)
  have bound : j < xs.length := by
    apply Nat.lt_of_not_ge
    intro wrong
    rw [List.getElem?_eq_none (by omega)] at get
    contradiction
  unfold valid at cond
  unfold width at cond lt
  simp only [row,append]
  exact ⟨time,by omega,by omega,by omega,by omega,(addressed d.step d.ordinal).mpr
    ⟨a,mem,rfl⟩,trivial,trivial⟩

theorem coordinates (h : Canonical xs) (go : record d size xs m = some e) (l : Memory) :
    ∃ f, record d size xs l = some f ∧ f.ordinal = e.ordinal ∧
      f.rows.map Row.stamp = e.rows.map Row.stamp ∧
      (e.rows = f.rows ↔ ∀ i, Covered xs i → m i = l i) := by
  obtain ⟨ok,rfl⟩ := (recorded h).mp go
  have other := (recorded (d := d) (size := size) (m := l) h).mpr ⟨ok,rfl⟩
  refine ⟨_,other,rfl,?_,?_⟩
  · simp [append,List.map_map,row,Function.comp_def]
  · constructor
    · intro eq i secret
      have a := (recorded (d := d) (size := size) (m := m) h).mpr ⟨ok,rfl⟩
      obtain ⟨z,hit,addr,old,_⟩ := (secretRow h a).mp secret
      rw [eq] at hit
      have seen := (fields h other hit).2.2.2.2.2.2.1
      rw [addr] at seen
      exact old.symm.trans seen
    · intro same
      simp only [append]
      congr 1
      apply List.map_congr_left
      intro a hit
      rw [row,row,same _ ((addressed d.step d.ordinal).mpr ⟨a,hit,rfl⟩)]

end SoraSwap.CodeC10ScrubRecorder
