/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeAlias

/-!
A private call either leaves a register alone or saves it to a frame slot.
The checker tracks where the word resides at every PC in the callee.
A nested call can suspend a tracked frame only with its word in memory.
-/
namespace SoraSwap.CodeSpill
open CodeAlias (Group Machine Saved bank writes)
open CodeFlow (Text instruction fetch edges)

structure Plan where
  entry : Nat
  last : Nat
  exitPC : Nat
  store : Nat
  load : Nat
  base : Nat
  offset : Nat

/-- The tail after RET is an out-of-line branch of the large N3x helper.
    The shared abort block at 57 through 62 has no normal exit. -/
def region (p : Plan) (i : Nat) :=
  (p.entry ≤ i && i ≤ p.last) || (57 ≤ i && i ≤ 62)

def parked (p : Plan) (i : Nat) :=
  p.store != 0 && (i < p.entry || (p.store < i && (i ≤ p.load || p.exitPC < i)))

def saveWord (p : Plan) (r : Nat) :=
  0x31000000 + 65536 * p.base + 256 * r + p.offset

def loadWord (p : Plan) (r : Nat) :=
  0x30000000 + 65536 * r + 256 * p.base + p.offset

/-- Aligned stores at disjoint offsets from the same base do not
    overlap. Indirect pointers and nested frames must be isolated by
    the memory interpretation. -/
def clear (p : Plan) (w : Nat) :=
  w >>> 24 != 0x31 || (w % 8 == 0 &&
    ((w >>> 16) % 256 != p.base || w % 256 != p.offset))

/-- For the extended displacement, both r27 setups have three words.
    Forbid jumps or private resumptions into the middle of a setup. -/
def interior (p : Plan) (j : Nat) :=
  p.base == 27 && ((j ≤ p.store && p.store < j + 3) || (j ≤ p.load && p.load < j + 3))

/-- The ordinary ALU and load instructions have a destination in the
    second byte. Stores and control instructions have no such destination.
    Host effects and preservation of the caller frame are modeled separately. -/
def baseSafe (w : Nat) :=
  w >>> 24 == 0x31 || w >>> 24 ≥ 0x40 || (w >>> 16) % 256 != 31

def move (p : Plan) (r i j w : Nat) :=
  region p j && (!interior p j || i+1 == j) && (!parked p i || baseSafe w) &&
    if parked p i then
      if parked p j then clear p w
      else i == p.load && w == loadWord p r
    else if parked p j then i == p.store && w == saveWord p r
    else !writes w r

def row (t : Text) (p : Plan) (r i : Nat) :=
  match instruction t i with
  | .call _ => !interior p (i+1) && parked p i && region p (i+1) && parked p (i+1)
  | .ret => !parked p i
  | op => (edges i op).all fun j => move p r i j (fetch t i)

def check (t : Text) (p : Plan) (r : Nat) :=
  let pcs := List.range' p.entry (p.last + 1 - p.entry) ++ List.range' 57 6
  p.entry ≤ p.last && p.last < t.size && 62 < t.size &&
    !parked p p.entry &&
    (p.store == 0 || (p.offset < 256 && p.offset % 8 == 0 &&
      ((p.base == 31 && p.offset < 128) || (p.base == 27 && 128 ≤ p.offset)) && p.store < p.load && p.load < p.exitPC &&
      fetch t p.store == saveWord p r && fetch t p.load == loadWord p r)) &&
    pcs.all (row t p r)

structure Checked (t : Text) (p : Plan) (r : Nat) : Prop where
  start : region p p.entry = true
  live : parked p p.entry = false
  rows : ∀ i, region p i = true → row t p r i = true

variable {t : Text} {p : Plan} {r i j : Nat}

theorem checked (h : check t p r = true) : Checked t p r := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨first,_⟩,_⟩,live⟩,_⟩,rows⟩ := h
  refine ⟨by simp [region,first],live,?_⟩
  intro k mem
  apply List.all_eq_true.mp rows
  simp [region] at mem
  simp [List.mem_range']
  rcases mem with a | b
  · exact Or.inl ⟨k - p.entry,by omega,by omega⟩
  · exact Or.inr ⟨k - 57,by omega,by omega⟩

theorem ordinary (ok : Checked t p r) (h : region p i = true)
    (noCall : ∀ d, instruction t i ≠ .call d) (hit : j ∈ edges i (instruction t i)) :
    move p r i j (fetch t i) = true := by
  have localOK := ok.rows i h
  have normal : (edges i (instruction t i)).all (fun k => move p r i k (fetch t i)) = true := by
    unfold row at localOK
    cases inst : instruction t i <;> first | exact False.elim (noCall _ inst) | rfl | simpa only [inst] using localOK
  exact List.all_eq_true.mp normal j hit

variable {α : Type}

/-- Memory is indexed by dynamic activation. The cell starts empty and
    is written from the actual source register. The model permits no
    outside aliases to a live spill slot. -/
structure Frame (α : Type) where
  tag : Saved α
  cell : Option α

def action (p : Plan) (r i w : Nat) (a : α) (f : Frame α) : Frame α :=
  if parked p i then
    if clear p w then f else { f with cell := none }
  else if w == saveWord p r && i == p.store then { f with cell := some a }
  else f

theorem tag (f : Frame α) (a : α) (w : Nat) : (action p r i w a f).tag = f.tag := by
  unfold action
  split <;> split <;> rfl

def holds (p : Plan) (i : Nat) (a : Option α) (f : Frame α) :=
  region p i = true ∧
  if parked p i then f.cell = some f.tag.word else a = some f.tag.word

theorem follows {a b : α} {f : Frame α}
    (h : holds p i (some a) f)
    (edge : move p r i j (fetch t i) = true)
    (same : writes (fetch t i) r = false → b = a)
    (load : i = p.load → fetch t i = loadWord p r →
      ∀ v, f.cell = some v → b = v) :
    holds p j (some b) (action p r i (fetch t i) a f) := by
  simp only [move,Bool.and_eq_true] at edge
  refine ⟨edge.1.1.1,?_⟩
  rw [tag]
  obtain ⟨_,value⟩ := h
  obtain ⟨_,test⟩ := edge
  cases src : parked p i <;> cases dst : parked p j <;>
    simp [src,dst] at value test ⊢
  · exact (same test).trans value
  · simp [action,src,test.2,value,show (i == p.store) = true from beq_iff_eq.mpr test.1]
  · exact load test.1 test.2 _ value
  · simp [action,src,test,value]

end SoraSwap.CodeSpill
