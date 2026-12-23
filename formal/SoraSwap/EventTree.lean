/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StateRoot

/-! The application Merkle tree for Iroha execution events. Each original is
the bare adaptive encoding of one EventBox. Typed hashes, leaves and branch
nodes use the native marked digest. The commitment also authenticates count. -/
namespace SoraSwap.EventTree
open StateRoot (Bytes Word domain)

inductive Tree where
  | leaf (raw : Bytes)
  | branch (left right : Tree)

def Tree.data : Tree → List Bytes
  | .leaf raw => [raw]
  | .branch l r => l.data ++ r.data

abbrev Frontier := List (Option Tree)

def originals : Option Tree → List Bytes
  | none => []
  | some t => t.data

def content : Frontier → List Bytes
  | [] => []
  | t :: more => content more ++ originals t

def push (x : Tree) : Frontier → Frontier
  | [] => [some x]
  | none :: rest => some x :: rest
  | some y :: rest => none :: push (.branch y x) rest

def load (stack : Frontier) : List Bytes → Frontier
  | [] => stack
  | raw :: more => load (push (.leaf raw) stack) more

def finish (right : Option Tree) : Frontier → Option Tree
  | [] => right
  | none :: more => finish right more
  | some t :: more => finish (some (match right with
      | none => t
      | some r => .branch t r)) more

def build (xs : List Bytes) := finish none (load [] xs)

theorem pushed (t : Tree) (stack : Frontier) :
    content (push t stack) = content stack ++ t.data := by
  induction stack generalizing t with
  | nil => rfl
  | cons slot more ih =>
    cases slot <;> simp [push,content,originals,ih,Tree.data]

theorem loaded (stack : Frontier) (xs : List Bytes) :
    content (load stack xs) = content stack ++ xs := by
  induction xs generalizing stack with
  | nil => simp [load]
  | cons raw more ih => simp [load,ih,pushed,Tree.data]

theorem finished (right : Option Tree) (stack : Frontier) :
    originals (finish right stack) = content stack ++ originals right := by
  induction stack generalizing right with
  | nil => rfl
  | cons slot more ih =>
    cases slot <;> cases right <;> rw [finish,ih] <;>
      simp [content,originals,Tree.data]

theorem ordered (xs : List Bytes) : originals (build xs) = xs := by
  rw [build,finished,loaded]; simp [content,originals]

inductive Frame where
  | original (raw : Bytes)
  | pair (left right : Word)

def Frame.digest : Frame → Word
  | .original raw => StateRoot.hash (domain "iroha:merkle:leaf:v1" ++ (StateRoot.hash raw).val)
  | .pair l r => StateRoot.hash (domain "iroha:merkle:internal:v1" ++ l.val ++ r.val)

def Tree.top : Tree → Frame
  | .leaf raw => .original raw
  | .branch l r => .pair l.top.digest r.top.digest

def Tree.frames (t : Tree) : List Frame := t.top :: match t with
  | .leaf _ => []
  | .branch l r => l.frames ++ r.frames

def frames (xs : List Bytes) := ((build xs).map Tree.frames).getD []

/-- Binding only for the frames of the two supplied finite trees. -/
def Bound (xs ys : List Frame) :=
  ∀ x ∈ xs, ∀ y ∈ ys, x.digest = y.digest → x = y

def commit (xs : List Bytes) :=
  (build xs).map (fun t => (xs.length,t.top.digest))

def verify (anchor : Option (Nat × Word)) (xs : List Bytes) :=
  decide (xs.length < 2^64 ∧ commit xs = anchor)

theorem exact (s t : Tree) (safe : Bound s.frames t.frames)
    (ok : s.top.digest = t.top.digest) : s.data = t.data := by
  have same := safe s.top (by rw [Tree.frames.eq_def]; exact List.mem_cons_self)
    t.top (by rw [Tree.frames.eq_def]; exact List.mem_cons_self) ok
  induction s generalizing t with
  | leaf x =>
    cases t with
    | leaf y => simp [Tree.top] at same; rw [same]
    | branch => cases same
  | branch l r il ir =>
    cases t with
    | leaf => cases same
    | branch a b =>
      obtain ⟨left,right⟩ := Frame.pair.inj same
      have hl : Bound l.frames a.frames := by
        intro f hf g hg
        exact safe _ (by rw [Tree.frames]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hf))
          _ (by rw [Tree.frames]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hg))
      have hr : Bound r.frames b.frames := by
        intro f hf g hg
        exact safe _ (by rw [Tree.frames]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hf))
          _ (by rw [Tree.frames]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hg))
      have ltop := hl _ (by rw [Tree.frames.eq_def]; exact List.mem_cons_self)
        _ (by rw [Tree.frames.eq_def]; exact List.mem_cons_self) left
      have rtop := hr _ (by rw [Tree.frames.eq_def]; exact List.mem_cons_self)
        _ (by rw [Tree.frames.eq_def]; exact List.mem_cons_self) right
      rw [Tree.data,Tree.data,il a hl left ltop,ir b hr right rtop]

theorem complete {actual supplied : List Bytes}
    (safe : Bound (frames supplied) (frames actual))
    (ok : verify (commit actual) supplied = true) : supplied = actual := by
  have same := (of_decide_eq_true ok).2
  have l := ordered supplied
  have r := ordered actual
  unfold frames at safe
  unfold commit at same
  cases x : build supplied <;> cases y : build actual <;>
    simp only [x,y,Option.map_none,Option.map_some,Option.getD_some,Option.some.injEq,
      Prod.mk.injEq] at same safe l r
  · exact l.symm.trans r
  · contradiction
  · contradiction
  · exact l.symm.trans ((exact _ _ safe same.2).trans r)

end SoraSwap.EventTree
