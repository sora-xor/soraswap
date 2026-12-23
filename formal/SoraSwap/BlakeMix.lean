/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EdBytes

/-!
BLAKE2b, RFC 7693 §§2.6–3.2. Keep each of the four parallel
mixing lanes together. Between half rounds the permutation changes
columns into diagonals and back. All arithmetic here uses 64-bit words.
-/
namespace SoraSwap.BlakeMix
open SeedHash (W rot modulus)

structure Lane where
  a : W
  b : W
  c : W
  d : W

def mix (q : Lane) (x y : W) : Lane :=
  let a := q.a + q.b + x
  let d := (q.d ^^^ a).rotateRight 32
  let c := q.c + d
  let b := (q.b ^^^ c).rotateRight 24
  let a := a + b + y
  let d := (d ^^^ a).rotateRight 16
  let c := c + d
  let b := (b ^^^ c).rotateRight 63
  ⟨a,b,c,d⟩

/-- Intermediate values and all eight equations with explicit moduli. -/
def G (q : Lane) (x y : W) (z : Lane) :=
  ∃ a d c b : Nat,
    a = (q.a.toNat + q.b.toNat + x.toNat) % modulus ∧
    d = rot (q.d.toNat ^^^ a) 32 ∧
    c = (q.c.toNat + d) % modulus ∧
    b = rot (q.b.toNat ^^^ c) 24 ∧
    z.a.toNat = (a + b + y.toNat) % modulus ∧
    z.d.toNat = rot (d ^^^ z.a.toNat) 16 ∧
    z.c.toNat = (c + z.d.toNat) % modulus ∧
    z.b.toNat = rot (b ^^^ z.c.toNat) 63

theorem plus (a b c : W) :
    (a.toNat + b.toNat + c.toNat) % modulus = (a+b+c).toNat := by
  rw [BitVec.toNat_add,BitVec.toNat_add,Nat.mod_add_mod]
  rfl

theorem sum (a b : W) :
    (a.toNat + b.toNat) % modulus = (a+b).toNat :=
  (BitVec.toNat_add ..).symm

theorem rotate (x y : W) {n : Nat} (h : n < 64) :
    rot (x.toNat ^^^ y.toNat) n = ((x ^^^ y).rotateRight n).toNat := by
  rw [← BitVec.toNat_xor,SeedHash.rotation _ _ h]

theorem mixing (q : Lane) (x y : W) (z : Lane) : G q x y z ↔ mix q x y = z := by
  unfold G
  constructor
  · rintro ⟨a,d,c,b,rfl,rfl,rfl,rfl,ha,hd,hc,hb⟩
    rw [ha] at hd
    rw [hd] at hc
    rw [hc] at hb
    cases z
    simp only [plus,sum,rotate _ _ (by decide : 32 < 64),rotate _ _ (by decide : 24 < 64),
      rotate _ _ (by decide : 16 < 64),rotate _ _ (by decide : 63 < 64)] at ha hd hc hb
    rw [mix,Lane.mk.injEq]
    exact ⟨BitVec.eq_of_toNat_eq ha.symm,BitVec.eq_of_toNat_eq hb.symm,
      BitVec.eq_of_toNat_eq hc.symm,BitVec.eq_of_toNat_eq hd.symm⟩
  · rintro rfl
    refine ⟨_,_,_,_,rfl,rfl,rfl,rfl,?_⟩
    simp only [mix,plus,sum,rotate _ _ (by decide : 32 < 64),rotate _ _ (by decide : 24 < 64),
      rotate _ _ (by decide : 16 < 64),rotate _ _ (by decide : 63 < 64),and_self]

def sigma : List (List Nat) :=
  [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
   [14,10,4,8,9,15,13,6,1,12,0,2,11,7,5,3],
   [11,8,12,0,5,2,15,13,10,14,3,6,7,1,9,4],
   [7,9,3,1,13,12,11,14,2,6,5,10,4,0,15,8],
   [9,0,5,7,2,4,10,15,14,1,11,12,6,8,3,13],
   [2,12,6,10,0,11,8,3,4,13,7,5,15,14,1,9],
   [12,5,1,15,14,13,4,10,0,7,6,3,9,2,8,11],
   [13,11,7,14,12,1,3,9,5,0,15,4,8,6,2,10],
   [6,15,14,9,11,3,0,8,12,2,13,7,1,4,10,5],
   [10,2,8,4,7,6,1,5,15,11,9,14,3,12,13,0]]

def slot (i j : Nat) := ((sigma[i%10]?).getD [])[j]?.getD 0

theorem schedule :
    sigma.length = 10 ∧ ∀ i : Fin 12,
      let row := (List.range 16).map (slot i.val)
      row.Nodup ∧ ∀ k ∈ row, k < 16 := by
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
  mix q (m[slot i j]?.getD 0) (m[slot i (j+1)]?.getD 0)

def half (m : List W) (i j : Nat) (v : Grid) : Grid :=
  ⟨lane m i j v.p,lane m i (j+2) v.q,lane m i (j+4) v.r,lane m i (j+6) v.s⟩

def round (m : List W) (i : Nat) (v : Grid) :=
  columns (half m i 8 (diagonal (half m i 0 v)))

def Mixed (m : List W) (i j : Nat) (v w : Grid) :=
  let word := fun n => m[slot i (j+n)]?.getD 0
  G v.p (word 0) (word 1) w.p ∧ G v.q (word 2) (word 3) w.q ∧
  G v.r (word 4) (word 5) w.r ∧ G v.s (word 6) (word 7) w.s

def Round (m : List W) (i : Nat) (v w : Grid) :=
  ∃ t, Mixed m i 0 v t ∧ Mixed m i 8 (diagonal t) (diagonal w)

theorem lanes (m : List W) (i j : Nat) (v w : Grid) : Mixed m i j v w ↔ half m i j v = w := by
  cases w
  simp only [Mixed,mixing,half,lane,Grid.mk.injEq]
  rfl

theorem indexed (m : List W) (i : Nat) (v w : Grid) : Round m i v w ↔ round m i v = w := by
  simp only [Round,lanes]
  constructor
  · rintro ⟨t,rfl,h⟩
    exact congrArg columns h
  · rintro rfl
    exact ⟨_,rfl,rfl⟩

end SoraSwap.BlakeMix
