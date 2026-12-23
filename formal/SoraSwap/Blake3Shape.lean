/- SPDX-License-Identifier: Apache-2.0 -/
import Std

/-! Binary tree for the BLAKE3 argument digest. The reference relation
chooses any complete left subtree at least as large as its nonempty
sibling. The executable split uses the logarithm of the number of
nonfinal chunks. Both give exactly the same tree, including counters. -/
namespace SoraSwap.Blake3Shape

abbrev Bytes := List UInt8

inductive Tree where
  | leaf (counter : Nat) (data : Bytes)
  | node (left right : Tree)
  deriving DecidableEq

/-- Number of complete chunks preceding the last, reserving a final
    chunk even for an empty message or an exact multiple of 1024. -/
def before (n : Nat) := (n - 1) / 1024

def width (n : Nat) := 2 ^ (before n).log2

inductive Valid : Nat → Bytes → Tree → Prop
  | small {i : Nat} {xs : Bytes} (short : xs.length ≤ 1024) : Valid i xs (.leaf i xs)
  | pair {i h : Nat} {xs ys : Bytes} {l r : Tree} (full : xs.length = 2^h * 1024)
      (used : 0 < ys.length) (order : ys.length ≤ xs.length)
      (left : Valid i xs l) (right : Valid (i + 2^h) ys r) :
      Valid i (xs ++ ys) (.node l r)

def build : Nat → Nat → Bytes → Tree
  | 0, i, xs => .leaf i xs
  | fuel+1, i, xs =>
    if xs.length ≤ 1024 then .leaf i xs else
      let size := width xs.length
      .node (build fuel i (xs.take (size * 1024)))
        (build fuel (i + size) (xs.drop (size * 1024)))

def plan (i : Nat) (xs : Bytes) := build (before xs.length) i xs

variable {n h i fuel : Nat} {xs ys : Bytes} {tree : Tree}

theorem partition (large : 1024 < n) :
    0 < width n ∧ width n * 1024 < n ∧ n ≤ width n * 1024 * 2 := by
  have pos : before n ≠ 0 := by unfold before; omega
  have top := Nat.log2_self_le pos
  have low := Nat.lt_log2_self (n := before n)
  rw [Nat.pow_succ] at low
  have nz : 0 < width n := Nat.pow_pos (by decide)
  unfold width before at *
  omega

theorem forced (used : 2^h * 1024 < n) (upper : n ≤ 2^h * 1024 * 2) :
    width n = 2^h := by
  have nz : 0 < 2^h := Nat.pow_pos (by decide)
  have pos : before n ≠ 0 := by unfold before; omega
  have found : (before n).log2 = h := by
    rw [Nat.log2_eq_iff pos,Nat.pow_succ]
    unfold before
    omega
  rw [width,found]

theorem valid (bound : before xs.length ≤ fuel) : Valid i xs (build fuel i xs) := by
  induction fuel generalizing i xs with
  | zero =>
    unfold before at bound
    exact .small (by omega)
  | succ fuel ih =>
    rw [build]
    split
    · exact .small (by assumption)
    next large =>
      obtain ⟨pos,used,upper⟩ := partition (Nat.lt_of_not_ge large)
      let size := width xs.length * 1024
      have len : (xs.take size).length = size := by rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt used)]
      have tail : (xs.drop size).length = xs.length - size := List.length_drop
      have a : before (xs.take size).length ≤ fuel := by
        rw [len]; unfold before at bound ⊢; unfold size; omega
      have b : before (xs.drop size).length ≤ fuel := by
        rw [tail]; unfold before at bound ⊢; unfold size; omega
      have merge := Valid.pair (h := (before xs.length).log2) len
        (by rw [tail]; unfold size; omega) (by rw [tail,len]; unfold size; omega)
        (ih (i := i) a) (ih b)
      rw [List.take_append_drop] at merge
      exact merge

theorem build_eq (trace : Valid i xs tree) (bound : before xs.length ≤ fuel) :
    build fuel i xs = tree := by
  induction trace generalizing fuel with
  | small short =>
    cases fuel with
    | zero => rfl
    | succ => rw [build,ite_eq_left short]
  | @pair i h xs ys l r full used order left right ihl ihr =>
    rw [List.length_append] at bound
    have pos : 0 < 2^h := Nat.pow_pos (by decide)
    have size : width (xs.length + ys.length) = 2^h := forced (by omega) (by omega)
    unfold before at bound
    cases fuel with
    | zero => omega
    | succ fuel =>
      have large : ¬ xs.length + ys.length ≤ 1024 := by omega
      rw [build,List.length_append,ite_eq_right large,size]
      dsimp only
      rw [← full,List.take_left,List.drop_left,
        ihl (by unfold before; omega),ihr (by unfold before; omega)]

theorem unique : Valid i xs tree ↔ plan i xs = tree :=
  ⟨fun ok => build_eq ok (Nat.le_refl _),fun eq => eq ▸ valid (Nat.le_refl _)⟩

def chunks : Tree → List (Nat × Bytes)
  | .leaf i data => [(i,data)]
  | .node l r => chunks l ++ chunks r

theorem Valid.bytes (ok : Valid i xs tree) : (chunks tree).flatMap Prod.snd = xs := by
  induction ok with
  | small => simp [chunks]
  | pair _ _ _ _ _ il ir => rw [chunks,List.flatMap_append,il,ir]

theorem Valid.counters (ok : Valid i xs tree) :
    (chunks tree).map Prod.fst = List.range' i (before xs.length + 1) := by
  induction ok with
  | @small i xs short =>
    have h : before xs.length = 0 := by unfold before; omega
    rw [chunks,List.map_singleton,h,List.range'_one]
  | @pair i h xs ys l r full used order left right il ir =>
    have pos : 0 < 2^h := Nat.pow_pos (by decide)
    have count : before xs.length + 1 = 2^h := by unfold before; omega
    rw [chunks,List.map_append,il,ir,count,List.range'_append_1,List.length_append]
    congr 1
    unfold before
    omega

theorem Valid.bound (ok : Valid i xs tree) (room : i + before xs.length < 2^64)
    {j : Nat} {part : Bytes} (mem : (j,part) ∈ chunks tree) : j < 2^64 := by
  have present : j ∈ (chunks tree).map Prod.fst := List.mem_map.mpr ⟨_,mem,rfl⟩
  rw [ok.counters,List.mem_range'] at present
  obtain ⟨k,limit,rfl⟩ := present
  omega

theorem layout (xs : Bytes) :
    let leaves := chunks (plan 0 xs)
    leaves.flatMap Prod.snd = xs ∧ leaves.map Prod.fst = List.range' 0 (before xs.length + 1) ∧
      leaves.length = before xs.length + 1 := by
  have ok : Valid 0 xs (plan 0 xs) := unique.mpr rfl
  exact ⟨ok.bytes,ok.counters,by simpa using congrArg List.length ok.counters⟩

end SoraSwap.Blake3Shape
