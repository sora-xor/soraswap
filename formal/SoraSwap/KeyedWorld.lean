/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ArgumentHash
import SoraSwap.StateRoot
import SoraSwap.NoritoChecksum

/-! The keyed State profile of certified Iroha execution. Keys contain
bare Norito originals. Digests are raw 32-byte BLAKE3 values. -/
namespace SoraSwap.KeyedWorld
open StateRoot (Bytes Word)
open NoritoChecksum (little)

structure Position where
  table : Bytes
  key : Bytes
  deriving DecidableEq

def Position.valid (p : Position) :=
  !p.table.isEmpty && p.table.all (fun b =>
    (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) ||
    b == 95 || b == 46) && p.table.length + 1 + p.key.length ≤ 4294967295 / 9

def Position.right (p : Position) (bit : UInt32) :=
  let i := bit.toNat
  ((p.table ++ [0] ++ p.key)[i / 9]?).any (fun b =>
    i % 9 == 0 || ((b.toNat >>> (8 - i % 9)) &&& 1) != 0)

def Position.before (x y : Position) :=
  x.table < y.table ∨ x.table = y.table ∧ x.key < y.key

instance (x y : Position) : Decidable (x.before y) := by
  unfold Position.before; infer_instance

structure Row where
  pos : Position
  data : Bytes
  deriving DecidableEq

structure Summary where
  count : Nat
  digest : Word
  deriving DecidableEq

structure Opening where
  key : Word
  value : Word
  deriving DecidableEq

inductive Frame where
  | key (p : Position)
  | value (k : Word) (data : Bytes)
  | leaf (x : Opening)
  | branch (bit : UInt32) (left right : Summary)
  | root (schema : Word) (top : Summary)
  deriving DecidableEq

def Summary.bytes (s : Summary) := little 8 s.count ++ s.digest.val

def Frame.payload : Frame → Bytes
  | .key p => [1] ++ little 8 p.table.length ++ p.table ++ p.key
  | .value k data => [2] ++ k.val ++ little 8 data.length ++ data
  | .leaf x => [3] ++ x.key.val ++ x.value.val
  | .branch bit l r => [4] ++ little 4 bit.toNat ++ l.bytes ++ r.bytes
  | .root schema top => [5] ++ schema.val ++ top.bytes

def Frame.bytes (f : Frame) :=
  StateRoot.domain "iroha:keyed-state:radix:blake3:v1" ++ f.payload

def digest (f : Frame) : Word := ⟨ArgumentHash.digest f.bytes,ArgumentHash.length _⟩

def empty : Summary := ⟨0,⟨List.replicate 32 0,by simp⟩⟩

def Position.hash (p : Position) := digest (.key p)

def Row.opening (r : Row) : Opening := ⟨r.pos.hash,digest (.value r.pos.hash r.data)⟩

def Opening.summary (x : Opening) : Summary := ⟨1,digest (.leaf x)⟩

def branch (bit : UInt32) (l r : Summary) : Summary :=
  ⟨l.count+r.count,digest (.branch bit l r)⟩

def commitment (schema : Word) (s : Summary) := digest (.root schema s)

inductive Tree where
  | leaf (row : Row)
  | node (bit : UInt32) (left right : Tree)

def Tree.rows : Tree → List Row
  | .leaf row => [row]
  | .node _ l r => l.rows ++ r.rows

def Tree.summary : Tree → Summary
  | .leaf row => row.opening.summary
  | .node bit l r => branch bit l.summary r.summary

def Tree.frames : Tree → List Frame
  | .leaf row => [.leaf row.opening,.key row.pos,.value row.pos.hash row.data]
  | .node bit l r => .branch bit l.summary r.summary :: (l.frames ++ r.frames)

def Tree.terminal (p : Position) : Tree → Row
  | .leaf r => r
  | .node bit l r => if p.right bit then r.terminal p else l.terminal p

def Tree.Routed : Tree → Prop
  | .leaf _ => True
  | .node bit l r =>
    (∀ x ∈ l.rows, x.pos.right bit = false) ∧ (∀ x ∈ r.rows, x.pos.right bit = true) ∧
      l.Routed ∧ r.Routed

abbrev World := Option Tree

def top (db : World) := (db.map Tree.summary).getD empty

def rows (db : World) := (db.map Tree.rows).getD []

def root (schema : Word) (db : World) := commitment schema (top db)

def frames (schema : Word) (db : World) :=
  Frame.root schema (top db) :: (db.map Tree.frames).getD []

def Ordered (db : World) := (rows db).Pairwise (fun x y => x.pos.before y.pos)

def Routed (db : World) := ∀ t, db = some t → t.Routed

/-- Binding is needed only between the specified finite frame lists. -/
def Bound (xs ys : List Frame) :=
  ∀ a ∈ xs, ∀ b ∈ ys, digest a = digest b → a = b

theorem restrict {a b x y : List Frame} (h : Bound a b) (l : x ⊆ a) (r : y ⊆ b) : Bound x y :=
  fun f i g j => h f (l i) g (r j)

theorem count (t : Tree) : t.summary.count = t.rows.length ∧ 0 < t.summary.count := by
  induction t with
  | leaf => exact ⟨rfl,by exact Nat.zero_lt_succ _⟩
  | node bit l r hl hr =>
    change l.summary.count + r.summary.count = (l.rows ++ r.rows).length ∧
      0 < l.summary.count + r.summary.count
    rw [List.length_append]
    omega

theorem cardinality (db : World) : (top db).count = (rows db).length := by
  cases db with
  | none => rfl
  | some t => exact (count t).1

theorem terminal {t : Tree} {row : Row} (ok : t.Routed) (mem : row ∈ t.rows) :
    t.terminal row.pos = row := by
  induction t with
  | leaf x =>
    have eq : row = x := List.mem_singleton.mp mem
    exact eq.symm
  | node bit l r left rhs =>
    obtain ⟨lo,hi,a,b⟩ := ok
    rcases List.mem_append.mp mem with h|h
    · simpa only [Tree.terminal,lo _ h,Bool.false_eq_true,ite_false] using left a h
    · simpa only [Tree.terminal,hi _ h,ite_true] using rhs b h

end SoraSwap.KeyedWorld
