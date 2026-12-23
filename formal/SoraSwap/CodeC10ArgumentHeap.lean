/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ArgumentWords

/-! Materialize decoded flat pointer arguments. The INPUT allocator aligns
each start and keeps the exact end. A spill to HEAP uses the aligned
allocation size and leaves INPUT available for later, shorter entries.
Gas admission, ownership and allocator preflight are external decisions. -/
namespace SoraSwap.CodeC10ArgumentHeap
open CodeC10Region (Memory)
open CodeC10BytePC (Word)
open NoritoChecksum (Bytes)

structure Cursor where
  heap : Nat
  input : Nat
  deriving DecidableEq, Repr

def fresh : Cursor := ⟨0x100000,0x200000⟩

def Valid (c : Cursor) :=
  0x100000 ≤ c.heap ∧ c.heap ≤ 0x200000 ∧ c.heap % 8 = 0 ∧
    0x200000 ≤ c.input ∧ c.input ≤ 0x210000

instance (c : Cursor) : Decidable (Valid c) := by unfold Valid; infer_instance

def align (n : Nat) := (n+7)/8*8

def Owned (c : Cursor) (i : Nat) :=
  (0x100000 ≤ i ∧ i < c.heap) ∨ (0x200000 ≤ i ∧ i < c.input)

def reserve (c : Cursor) (size : Nat) : Option (Nat × Cursor) :=
  if size = 0 then none
  else if align c.input + size ≤ 0x210000 then
    some (align c.input,⟨c.heap,align c.input + size⟩)
  else if c.heap + align size ≤ 0x200000 then
    some (c.heap,⟨c.heap + align size,c.input⟩)
  else none

structure Space (c d : Cursor) (a size : Nat) : Prop where
  valid : Valid d
  previous : ∀ i, Owned c i → Owned d i
  nonempty : 0 < size
  aligned : a % 8 = 0
  address : 0 < a ∧ a + size ≤ 0x210000
  block : ∀ i < size, Owned d (a+i) ∧ ¬ Owned c (a+i)

variable {c d : Cursor} {size a : Nat} {m : Memory}

theorem reserved (ok : Valid c) (h : reserve c size = some (a,d)) : Space c d a size := by
  unfold Valid at ok
  unfold reserve at h
  split at h
  · contradiction
  split at h
  · cases Option.some.inj h
    constructor <;> simp only [Valid,Owned,align] at * <;> intros <;> omega
  split at h
  · cases Option.some.inj h
    constructor <;> simp only [Valid,Owned,align] at * <;> intros <;> omega
  contradiction

def copy (m : Memory) (a : Nat) (raw : Bytes) : Memory :=
  fun i => if a ≤ i ∧ i < a + raw.length then (raw[i-a]?.getD 0).toBitVec else m i

theorem preserve {raw : Bytes} (space : Space c d a raw.length)
    {i : Nat} (old : Owned c i) : copy m a raw i = m i := by
  apply ite_eq_right
  intro hit
  have no := (space.block (i-a) (by omega)).2
  rw [Nat.add_sub_of_le hit.1] at no
  exact no old

structure Output where
  cursor : Cursor
  mem : Memory
  words : List Word

def scatter (c : Cursor) (m : Memory) : List Bytes → Option Output
  | [] => some ⟨c,m,[]⟩
  | raw::xs => do
    let (a,d) ← reserve c raw.length
    let rem ← scatter d (copy m a raw) xs
    return {rem with words := BitVec.ofNat 64 a :: rem.words}

def Contains (c d : Cursor) (m : Memory) (w : Word) (raw : Bytes) :=
  w.toNat % 8 = 0 ∧ 0 < w.toNat ∧ w.toNat + raw.length ≤ 0x210000 ∧
  0 < raw.length ∧ ∀ i, ∀ h : i < raw.length,
    Owned d (w.toNat+i) ∧ ¬ Owned c (w.toNat+i) ∧ m (w.toNat+i) = raw[i].toBitVec

def Split (ws : List Word) (xs : List Bytes) :=
  ∀ (i j : Nat) (x y : Bytes) (u v : Word), i < j → xs[i]? = some x → xs[j]? = some y →
    ws[i]? = some u → ws[j]? = some v →
      u.toNat + x.length ≤ v.toNat ∨ v.toNat + y.length ≤ u.toNat

structure Packed (c : Cursor) (m : Memory) (xs : List Bytes) (out : Output) : Prop where
  valid : Valid out.cursor
  previous : ∀ i, Owned c i → Owned out.cursor i ∧ out.mem i = m i
  count : out.words.length = xs.length
  copied : ∀ (i : Nat) (x : Bytes), xs[i]? = some x →
    ∃ w, out.words[i]? = some w ∧ Contains c out.cursor out.mem w x
  apart : Split out.words xs

variable {xs : List Bytes} {out : Output} {raw : Bytes}

theorem first (space : Space c d a raw.length)
    (tail : Packed d (copy m a raw) xs out) :
    Contains c out.cursor out.mem (BitVec.ofNat 64 a) raw := by
  have range := space.address
  simp only [Contains,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show a < 2^64 by omega)]
  refine ⟨space.aligned,range.1,range.2,space.nonempty,?_⟩
  intro i lt
  obtain ⟨yes,no⟩ := space.block i lt
  obtain ⟨kept,eq⟩ := tail.previous _ yes
  refine ⟨kept,no,?_⟩
  simp [eq,copy,lt]

theorem separated {b : Word} {y : Bytes} (space : Space c d a raw.length)
    (later : Contains d out.cursor out.mem b y) :
    a + raw.length ≤ b.toNat ∨ b.toNat + y.length ≤ a := by
  apply Classical.byContradiction
  intro fail
  let k := max a b.toNat
  have yes := (space.block (k-a) (by have := space.nonempty; unfold k; omega)).1
  have no := (later.2.2.2.2 (k-b.toNat) (by have := later.2.2.2.1; unfold k; omega)).2.1
  rw [Nat.add_sub_of_le (show a ≤ k from Nat.le_max_left ..)] at yes
  rw [Nat.add_sub_of_le (show b.toNat ≤ k from Nat.le_max_right ..)] at no
  exact no yes

theorem packed (ok : Valid c) (hit : scatter c m xs = some out) : Packed c m xs out := by
  induction xs generalizing c m out with
  | nil =>
    cases Option.some.inj hit
    exact ⟨ok, fun _ h => ⟨h,rfl⟩,rfl,by simp,by simp [Split]⟩
  | cons raw xs ih =>
    simp only [scatter,bind,pure,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq] at hit
    obtain ⟨a,d,take,z,next,rfl⟩ := hit
    have space := reserved ok take
    have tail := ih space.valid next
    refine ⟨tail.valid,?_,congrArg Nat.succ tail.count,?_,?_⟩
    · intro i old
      obtain ⟨rem,eq⟩ := tail.previous i (space.previous i old)
      exact ⟨rem,eq.trans (preserve space old)⟩
    · intro i x key
      cases i with
      | zero =>
        cases Option.some.inj key
        exact ⟨_,rfl,first (out := z) space tail⟩
      | succ i =>
        obtain ⟨w,get,al,pos,lim,len,block⟩ := tail.copied i _ key
        refine ⟨w,get,al,pos,lim,len,?_⟩
        intro j lt
        obtain ⟨inside,no,eq⟩ := block j lt
        exact ⟨inside,fun old => no (space.previous _ old),eq⟩
    · intro i j x y u v lt hx hy hu hv
      cases j with
      | zero => omega
      | succ j =>
        cases i with
        | succ i => exact tail.apart i j x y u v (by omega) hx hy hu hv
        | zero =>
          cases Option.some.inj hx
          cases Option.some.inj hu
          obtain ⟨b,hb,later⟩ := tail.copied j y hy
          cases Option.some.inj (hb.symm.trans hv)
          have limit := space.address
          simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show a < 2^64 by omega)]
          exact separated space later

/-- Reserve enough space for the entire batch to spill. No assumption about
how much of the existing INPUT window is occupied is needed. -/
theorem capacity (ok : Valid c) (bounded : ∀ x ∈ xs, 0 < x.length ∧ x.length ≤ 336)
    (room : c.heap + 336 * xs.length ≤ 0x200000) (m : Memory) :
    ∃ z, scatter c m xs = some z ∧ z.cursor.heap ≤ c.heap + 336 * xs.length := by
  induction xs generalizing c m with
  | nil => exact ⟨_,rfl,by simp⟩
  | cons x xs ih =>
    have head := bounded _ List.mem_cons_self
    rw [List.length_cons] at room
    have yes : ∃ a d, reserve c x.length = some (a,d) ∧ d.heap ≤ c.heap + 336 := by
      simp only [reserve,show ¬ x.length = 0 by omega,↓reduceIte]
      split
      · exact ⟨_,_,rfl,by simp⟩
      · rw [ite_eq_left (show c.heap + align x.length ≤ 0x200000 by unfold align; omega)]
        exact ⟨_,_,rfl,by simp only [align]; omega⟩
    obtain ⟨a,d,step,lim⟩ := yes
    obtain ⟨z,post,space⟩ := ih (reserved ok step).valid
      (fun y hit => bounded y (List.mem_cons_of_mem _ hit)) (by omega) (copy m a x)
    refine ⟨{z with words := BitVec.ofNat 64 a :: z.words},?_,?_⟩
    · simp [scatter,step,post]
    · change z.cursor.heap ≤ _
      rw [List.length_cons]
      omega

theorem untouched (ok : Valid c) (hit : scatter c m xs = some out)
    {i : Nat} (free : ¬Owned out.cursor i) : out.mem i = m i := by
  induction xs generalizing c m out with
  | nil => cases Option.some.inj hit; rfl
  | cons x xs ih =>
    simp only [scatter,bind,pure,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq] at hit
    obtain ⟨a,d,take,z,next,rfl⟩ := hit
    have space := reserved ok take
    have tail := packed space.valid next
    refine (ih space.valid next free).trans ?_
    apply ite_eq_right
    intro between
    have owned := (space.block (i-a) (by omega)).1
    rw [Nat.add_sub_of_le between.1] at owned
    exact free (tail.previous i owned).1

-- Allocation decisions never inspect the contents of the old buffers.
theorem replace (hit : scatter c m xs = some out) (n : Memory) :
    ∃ other, scatter c n xs = some other ∧ other.words = out.words ∧ other.cursor = out.cursor ∧
      ∀ i, m i = n i → out.mem i = other.mem i := by
  induction xs generalizing c m n out with
  | nil => cases Option.some.inj hit; exact ⟨_,rfl,rfl,rfl,fun _ h => h⟩
  | cons x xs ih =>
    simp only [scatter,bind,pure,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq] at hit
    obtain ⟨a,d,step,z,next,rfl⟩ := hit
    obtain ⟨v,go,words,cursor,equal⟩ := ih next (copy n a x)
    refine ⟨{v with words := BitVec.ofNat 64 a :: v.words},by simp [scatter,step,go],
      congrArg (_ :: ·) words,cursor,?_⟩
    intro i same
    exact equal i (by simp [copy,same])

end SoraSwap.CodeC10ArgumentHeap
