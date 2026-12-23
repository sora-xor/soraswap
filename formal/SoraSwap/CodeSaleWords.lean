/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSpill

/-!
Word provenance for create_token_sale. Interpret the argument table at
entry, direct frame saves, and the corresponding reloads. A frame cell
models a word in the current callee. The two callees are leaves and save
each tracked cell before using it. Their slots must be isolated from
indirect stores and host effects. Other destination values are arbitrary.
-/
namespace SoraSwap.CodeSaleWords
open CodeFlow (Text fetch)
open CodeSelection (Algebra)

inductive Field where
  | domain
  | asset
  | supply
  deriving DecidableEq

def index : Field → Nat
  | .domain => 1
  | .asset => 2
  | .supply => 5

def register : Field → Nat
  | .domain => 23
  | .asset => 9
  | .supply => 6

structure Bank (α : Type) where
  reg : Nat → α
  cell : Nat → α

variable {α : Type}

abbrev Changes (α : Type) := Nat → Nat → Bank α → Nat → α

/-- Registration and the three additional numeric services in the
    caller have the modeled host destination range r10 through r15. -/
def writes (w r : Nat) :=
  if [0x60000020,0x62010147,0x6201014d,0x6201014f].contains w then 10 ≤ r && r ≤ 15
  else CodeAlias.writes w r

def restores (i : Nat) := [1272,1273,6603,6606,6607].contains i

/-- The frame model is used only for the indicated reloads. For
    unrelated instructions an arbitrary change may depend on all words
    and on the index within the history. -/
def next (load : α → Nat → α) (fresh : Nat → α) (i w : Nat) (b : Bank α) : Bank α where
  reg r :=
    if i == 4462 && w == 0x201b0a00 && r == 27 then b.reg 10
    else if w >>> 24 == 0x30 && (w >>> 16) % 256 == r && w % 256 < 128 &&
        (w >>> 8) % 256 == 27 && (4464 ≤ i && i ≤ 4468) then load (b.reg 27) (w % 256)
    else if w >>> 24 == 0x30 && (w >>> 16) % 256 == r && w % 256 < 128 &&
        (w >>> 8) % 256 == 31 && restores i then b.cell (w % 256)
    else if writes w r then fresh r else b.reg r
  cell off :=
    if w >>> 16 == 0x311f && w % 256 == off then b.reg ((w >>> 8) % 256)
    else b.cell off

def replay (t : Text) (a : Algebra α) (cells : Nat → α) (change : Changes α) :
    List Nat → Bank α
  | [] => ⟨a.reg,cells⟩
  | i :: prior =>
    let b := replay t a cells change prior
    next a.load (change prior.length i b) i (fetch t i) b

inductive Place where
  | table (r : Nat)
  | live
  | saved (off : Nat)
  | abort
  deriving DecidableEq

def first (i : Nat) := 1241 ≤ i && i ≤ 1276
def second (i : Nat) := 5934 ≤ i && i ≤ 6632
def aborting (i : Nat) := 1091 ≤ i && i ≤ 1096

/-- The block after RET in the second callee is out of line and
    rejoins before restoration. -/
def save (store load last off i : Nat) : Place :=
  if store < i && (i ≤ load || last < i) then .saved off else .live

def place (k : Field) (i : Nat) : Place :=
  if aborting i then .abort
  else if first i then
    match k with
    | .asset => save 1243 1272 1276 16 i
    | .domain => save 1244 1273 1276 24 i
    | .supply => .live
  else if second i then
    match k with
    | .supply => save 5940 6603 6611 64 i
    | .asset => save 5943 6606 6611 88 i
    | .domain => save 5944 6607 6611 96 i
  else if i ≤ 4462 then .table 10
  else if i ≤ 4463 + index k then .table 27
  else .live

def observe (k : Field) (load : α → Nat → α) (b : Bank α) : Place → Option α
  | .table r => some (load (b.reg r) (8 * index k))
  | .live => some (b.reg (register k))
  | .saved off => some (b.cell off)
  | .abort => none

inductive Expr where
  | reg (r : Nat)
  | cell (off : Nat)
  | fresh (r : Nat)
  | load (base : Expr) (off : Nat)
  deriving DecidableEq

def symbolic : Bank Expr := ⟨.reg,.cell⟩

def eval (load : α → Nat → α) (fresh : Nat → α) (b : Bank α) : Expr → α
  | .reg r => b.reg r
  | .cell off => b.cell off
  | .fresh r => fresh r
  | .load base off => load (eval load fresh b base) off

/-- Check the literal instruction whenever the tracked value changes
    location. While a cell is live, disallow frame-pointer writes and
    overlapping unaligned stores. -/
def follows (k : Field) (i j w : Nat) :=
  let before := place k i
  let after := place k j
  let keep := match before with
    | .saved _ => CodeSpill.baseSafe w && (w >>> 24 != 0x31 || w % 8 == 0)
    | _ => true
  keep && (after == .abort ||
    decide (observe k Expr.load (next Expr.load Expr.fresh i w symbolic) after =
      observe k Expr.load symbolic before))

def Holds (a : Algebra α) (b : Bank α) (i : Nat) (k : Field) :=
  ∀ v, observe k a.load b (place k i) = some v → v = a.load (a.reg 10) (8 * index k)

variable {i j w : Nat} {k : Field} {a : Algebra α} {b : Bank α}

theorem initial (k : Field) (cells : Nat → α) :
    Holds a ⟨a.reg,cells⟩ 4442 k := by
  intro v hit
  exact (Option.some.inj hit).symm

theorem interpret (load : α → Nat → α) (fresh : Nat → α) (b : Bank α) (p : Place) :
    (observe k Expr.load symbolic p).map (eval load fresh b) = observe k load b p := by
  cases p <;> rfl

theorem step (load : α → Nat → α) (fresh : Nat → α) (b : Bank α) (p : Place) :
    (observe k Expr.load (next Expr.load Expr.fresh i w symbolic) p).map (eval load fresh b) =
      observe k load (next load fresh i w b) p := by
  cases p <;> simp only [observe,Option.map_some,Option.map_none,eval,next]
  all_goals (repeat' split) <;> rfl

theorem retained (old : Holds a b i k) (test : follows k i j w = true) (fresh : Nat → α) :
    Holds a (next a.load fresh i w b) j k := by
  intro v hit
  simp only [follows,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at test
  rcases test.2 with abort | edge
  · rw [abort] at hit
    contradiction
  · apply old v
    rw [← interpret _ fresh,← edge,step]
    exact hit

end SoraSwap.CodeSaleWords

