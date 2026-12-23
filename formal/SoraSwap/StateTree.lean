/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StateRoot

/-! Compressed Merkle-map point lookup. The root commits to the entry
    count and the exact node frames. Each step chooses a branch by the
    original 256-bit key, in MSB-first order. -/
namespace SoraSwap.StateTree
open StateRoot

inductive Tree where
  | entry (path bytes : Bytes)
  | fork (bit : UInt8) (shared : Word) (left right : Tree)

def Tree.count : Tree → Nat
  | .entry .. => 1
  | .fork _ _ l r => l.count + r.count

def Tree.node : Tree → Bytes
  | .entry p x => leaf (key p) (value x)
  | .fork i w l r => branch i w (hash l.node) (hash r.node)

def Tree.terminal (query : Word) : Tree → Bytes × Bytes
  | .entry p x => (p,x)
  | .fork i _ l r => if right query i then r.terminal query else l.terminal query

def Tree.read (t : Tree) (query : Bytes) : Option Bytes :=
  let (p,x) := t.terminal (key query)
  if p = query then some x else none

/-- Only the path traversed for this query matters to the binding proof. -/
def Tree.trace (query : Word) : Tree → List Bytes
  | .entry p x => [leaf (key p) (value x),keyFrame p,valueFrame x]
  | .fork i w l r => branch i w (hash l.node) (hash r.node) ::
      (if right query i then r.trace query else l.trace query)

structure Step where
  bit : UInt8
  shared : Word
  sibling : Word
  deriving DecidableEq

def Step.join (s : Step) (k child : Word) : Bytes :=
  if right k s.bit then branch s.bit s.shared s.sibling child
  else branch s.bit s.shared child s.sibling

def walk (k v : Word) : List Step → Bytes
  | [] => leaf k v
  | s :: ss => s.join k (hash (walk k v ss))

def frames (k v : Word) : List Step → List Bytes
  | [] => [leaf k v]
  | s :: ss => walk k v (s :: ss) :: frames k v ss

def canonical (k : Word) : Nat → List Step → Bool
  | _,[] => true
  | first,s :: ss =>
    decide (first ≤ s.bit.toNat ∧ s.shared = sharedBits k s.bit) &&
      canonical k (s.bit.toNat + 1) ss

def follows (query k : Word) (ss : List Step) :=
  ss.all fun s => decide (right query s.bit = right k s.bit)

variable {t : Tree} {query k v : Word} {ss : List Step}

theorem terminal_frames (t : Tree) (query : Word) :
    keyFrame (t.terminal query).1 ∈ t.trace query ∧
    valueFrame (t.terminal query).2 ∈ t.trace query := by
  induction t with
  | entry => simp [Tree.terminal,Tree.trace]
  | fork i w l r left rhs =>
    cases h : right query i <;> simp [Tree.terminal,Tree.trace,h,left,rhs]

theorem own_frame (t : Tree) (query : Word) : t.node ∈ t.trace query := by
  cases t <;> exact List.mem_cons_self

theorem first_frame (k v : Word) (ss : List Step) : walk k v ss ∈ frames k v ss := by
  cases ss <;> exact List.mem_cons_self

theorem descend (same : StateRoot.hash (walk k v ss) = StateRoot.hash t.node)
    (direction : follows query k ss = true)
    (safe : ¬ Conflict (frames k v ss) (t.trace query)) :
    key (t.terminal query).1 = k ∧ value (t.terminal query).2 = v := by
  have one := StateRoot.bind safe (first_frame ..) (own_frame ..) same
  induction ss generalizing t with
  | nil =>
    cases t with
    | entry => exact leaf_inj one.symm
    | fork => exact False.elim (separate _ _ _ _ _ _ one.symm)
  | cons s ss ih =>
    rw [follows,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at direction
    have tail : follows query k ss = true := direction.2
    clear same
    rw [walk,Step.join] at one
    cases t with
    | entry =>
      split at one <;> exact False.elim (separate _ _ _ _ _ _ one)
    | fork i w l r =>
      rw [Tree.node] at one
      split at one
      · rename_i side
        obtain ⟨rfl,_,_,child⟩ := branch_inj one
        have seen : right query s.bit = true := direction.1.trans side
        simp only [Tree.terminal,Tree.trace,seen,ite_true] at safe ⊢
        have next := restrict safe (List.subset_cons_of_subset _ (List.Subset.refl _))
          (List.subset_cons_of_subset _ (List.Subset.refl _))
        exact ih child tail next (StateRoot.bind next (first_frame ..) (own_frame ..) child)
      · rename_i side
        obtain ⟨rfl,_,child,_⟩ := branch_inj one
        have seen : right query s.bit ≠ true := by rw [direction.1]; exact side
        simp only [Tree.terminal,Tree.trace,ite_eq_right seen] at safe ⊢
        have next := restrict safe (List.subset_cons_of_subset _ (List.Subset.refl _))
          (List.subset_cons_of_subset _ (List.Subset.refl _))
        exact ih child tail next (StateRoot.bind next (first_frame ..) (own_frame ..) child)

theorem canonical_bound (k : Word) (first : Nat) (ss : List Step)
    (pass : canonical k first ss = true) (bound : first ≤ 256) :
    first + ss.length ≤ 256 := by
  induction ss generalizing first with
  | nil => simpa using bound
  | cons s ss ih =>
    obtain ⟨hit,tail⟩ := Bool.and_eq_true_iff.mp pass
    have le := (of_decide_eq_true hit).1
    have hi := s.bit.toNat_lt
    have := ih (s.bit.toNat+1) tail (by omega)
    rw [List.length_cons]
    omega

end SoraSwap.StateTree
