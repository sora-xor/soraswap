/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BodyHash

/-!
BLAKE3's 32-bit G function, message schedule and seven rounds.
The executable round indexes a fixed table. The specification iterates
one permutation and expresses each G as eight equations over naturals.
-/
namespace SoraSwap.Blake3Mix
open BodyHash (modulus rot)
abbrev W := BitVec 32

structure Lane where
  a : W
  b : W
  c : W
  d : W

def mix (q : Lane) (x y : W) : Lane :=
  let a := q.a + q.b + x
  let d := (q.d ^^^ a).rotateRight 16
  let c := q.c + d
  let b := (q.b ^^^ c).rotateRight 12
  let a := a + b + y
  let d := (d ^^^ a).rotateRight 8
  let c := c + d
  let b := (b ^^^ c).rotateRight 7
  ⟨a,b,c,d⟩

def G (q : Lane) (x y : W) (z : Lane) :=
  ∃ a d c b : Nat,
    a = (q.a.toNat + q.b.toNat + x.toNat) % modulus ∧
    d = rot (q.d.toNat ^^^ a) 16 ∧
    c = (q.c.toNat + d) % modulus ∧
    b = rot (q.b.toNat ^^^ c) 12 ∧
    z.a.toNat = (a + b + y.toNat) % modulus ∧
    z.d.toNat = rot (d ^^^ z.a.toNat) 8 ∧
    z.c.toNat = (c + z.d.toNat) % modulus ∧
    z.b.toNat = rot (b ^^^ z.c.toNat) 7

theorem plus (a b c : W) :
    (a.toNat + b.toNat + c.toNat) % modulus = (a+b+c).toNat := by
  rw [BitVec.toNat_add,BitVec.toNat_add,Nat.mod_add_mod]
  rfl

theorem sum (a b : W) :
    (a.toNat + b.toNat) % modulus = (a+b).toNat :=
  (BitVec.toNat_add ..).symm

theorem rotate (x y : W) {n : Nat} (h : n < 32) :
    rot (x.toNat ^^^ y.toNat) n = ((x ^^^ y).rotateRight n).toNat := by
  rw [← BitVec.toNat_xor,rot,modulus,Nat.or_mod_two_pow,BitVec.toNat_rotateRight,
    Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (x ^^^ y).isLt)]

theorem mixing (q : Lane) (x y : W) (z : Lane) : G q x y z ↔ mix q x y = z := by
  unfold G
  constructor
  · rintro ⟨a,d,c,b,rfl,rfl,rfl,rfl,ha,hd,hc,hb⟩
    rw [ha] at hd
    rw [hd] at hc
    rw [hc] at hb
    cases z
    simp only [plus,sum,rotate _ _ (by decide : 16 < 32),rotate _ _ (by decide : 12 < 32),
      rotate _ _ (by decide : 8 < 32),rotate _ _ (by decide : 7 < 32)] at ha hd hc hb
    rw [mix,Lane.mk.injEq]
    exact ⟨BitVec.eq_of_toNat_eq ha.symm,BitVec.eq_of_toNat_eq hb.symm,
      BitVec.eq_of_toNat_eq hc.symm,BitVec.eq_of_toNat_eq hd.symm⟩
  · rintro rfl
    refine ⟨_,_,_,_,rfl,rfl,rfl,rfl,?_⟩
    simp only [mix,plus,sum,rotate _ _ (by decide : 16 < 32),rotate _ _ (by decide : 12 < 32),
      rotate _ _ (by decide : 8 < 32),rotate _ _ (by decide : 7 < 32),and_self]

def permutation : List Nat := [2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8]

def order : Nat → List Nat
  | 0 => List.range 16
  | n+1 => permutation.map fun j => (order n)[j]?.getD 0

def sigma : List (List Nat) :=
  [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
   [2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8],
   [3,4,10,12,13,2,7,14,6,5,9,0,11,15,8,1],
   [10,7,12,9,14,3,13,15,4,0,11,2,5,8,1,6],
   [12,13,9,11,15,10,14,8,7,2,5,3,0,1,6,4],
   [9,14,11,5,8,12,15,1,13,3,0,10,2,6,4,7],
   [11,15,5,0,1,9,8,6,14,10,2,12,3,4,7,13]]

theorem schedule :
    sigma.length = 7 ∧ ∀ i : Fin 7,
      sigma[i.val]? = some (order i.val) ∧ (order i.val).length = 16 ∧
      (order i.val).Nodup ∧ ∀ k ∈ order i.val, k < 16 := by
  decide +kernel

structure Grid where
  p : Lane
  q : Lane
  r : Lane
  s : Lane

def diagonal (v : Grid) : Grid :=
  ⟨⟨v.p.a,v.q.b,v.r.c,v.s.d⟩, ⟨v.q.a,v.r.b,v.s.c,v.p.d⟩,
   ⟨v.r.a,v.s.b,v.p.c,v.q.d⟩, ⟨v.s.a,v.p.b,v.q.c,v.r.d⟩⟩

def columns (v : Grid) : Grid :=
  ⟨⟨v.p.a,v.s.b,v.r.c,v.q.d⟩, ⟨v.q.a,v.p.b,v.s.c,v.r.d⟩,
   ⟨v.r.a,v.q.b,v.p.c,v.s.d⟩, ⟨v.s.a,v.r.b,v.q.c,v.p.d⟩⟩

theorem undo (v : Grid) : columns (diagonal v) = v ∧ diagonal (columns v) = v :=
  ⟨rfl,rfl⟩

def lane (m : List W) (i j : Nat) (q : Lane) :=
  let row := sigma[i]?.getD []
  mix q (m[row[j]?.getD 0]?.getD 0) (m[row[j+1]?.getD 0]?.getD 0)

def half (m : List W) (i j : Nat) (v : Grid) : Grid :=
  ⟨lane m i j v.p,lane m i (j+2) v.q,lane m i (j+4) v.r,lane m i (j+6) v.s⟩

def round (m : List W) (i : Nat) (v : Grid) :=
  columns (half m i 8 (diagonal (half m i 0 v)))

def Mixed (m : List W) (i j : Nat) (v w : Grid) :=
  let word := fun n => m[(order i)[j+n]?.getD 0]?.getD 0
  G v.p (word 0) (word 1) w.p ∧ G v.q (word 2) (word 3) w.q ∧
  G v.r (word 4) (word 5) w.r ∧ G v.s (word 6) (word 7) w.s

def Round (m : List W) (i : Nat) (v w : Grid) :=
  ∃ t, Mixed m i 0 v t ∧ Mixed m i 8 (diagonal t) (diagonal w)

theorem lanes (m : List W) (i j : Nat) (v w : Grid) (h : i < 7) :
    Mixed m i j v w ↔ half m i j v = w := by
  have perm : sigma[i]? = some (order i) := (schedule.2 ⟨i,h⟩).1
  cases w
  simp only [Mixed,mixing,half,lane,Grid.mk.injEq,perm,Option.getD_some]
  rfl

theorem indexed (m : List W) (i : Nat) (v w : Grid) (h : i < 7) :
    Round m i v w ↔ round m i v = w := by
  simp only [Round,lanes _ _ _ _ _ h]
  constructor
  · rintro ⟨t,rfl,h⟩
    exact congrArg columns h
  · rintro rfl
    exact ⟨_,rfl,rfl⟩

end SoraSwap.Blake3Mix
