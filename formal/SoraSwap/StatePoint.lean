/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StateTree

/-! Verify an exact value against an independently authenticated accumulated
    state root. Local absence evidence may disclose only the two hashes at
    a different terminal leaf. It is not an Iroha inclusion response. -/
namespace SoraSwap.StatePoint
open StateRoot StateTree

abbrev Store := Option Tree

def body : Store → Bytes
  | none => empty
  | some t => t.node

def size : Store → Nat
  | none => 0
  | some t => t.count

def commitment (db : Store) := StateRoot.hash (root (size db) (StateRoot.hash (body db)))

def read (db : Store) (path : Bytes) := db.bind fun t => t.read path

def trace (db : Store) (path : Bytes) : List Bytes :=
  root (size db) (StateRoot.hash (body db)) ::
    match db with
    | none => [empty]
    | some t => t.trace (key path)

inductive Answer where
  | found (bytes : Bytes)
  | other (k v : Word)
  | vacant
  deriving DecidableEq

def Answer.result : Answer → Option Bytes
  | .found x => some x
  | _ => none

def Answer.anchor (q : Bytes) : Answer → Option (Word × Word)
  | .found x => some (key q,value x)
  | .other k v => some (k,v)
  | .vacant => none

def Answer.allowed (q : Bytes) : Answer → Bool
  | .found x => decide (x.length ≤ 1048576)
  | .other k _ => decide (k ≠ key q)
  | .vacant => true

structure Proof where
  version : Nat
  path : Bytes
  answer : Answer
  count : Nat
  steps : List Step
  deriving DecidableEq

def Proof.node (p : Proof) : Bytes :=
  match p.answer.anchor p.path with
  | some (k,v) => walk k v p.steps
  | none => empty

def Proof.head (p : Proof) := root p.count (StateRoot.hash p.node)

def Proof.frames (p : Proof) : List Bytes :=
  p.head :: (match p.answer with
    | .found x => keyFrame p.path :: valueFrame x :: StateTree.frames (key p.path) (value x) p.steps
    | .other k v => StateTree.frames k v p.steps
    | .vacant => [empty])

def Proof.valid (p : Proof) :=
  match p.answer.anchor p.path with
  | none => decide (p.count = 0 ∧ p.steps = [])
  | some (k,_) =>
    decide (0 < p.count ∧ (p.count = 1 ↔ p.steps = []) ∧ p.steps.length ≤ 256) &&
      canonical k 0 p.steps && follows (key p.path) k p.steps

def verify (trusted : Word) (q : Bytes) (p : Proof) :=
  decide (p.version = 1 ∧ p.path = q ∧ p.count < 2^64) && p.answer.allowed q &&
    p.valid && decide (StateRoot.hash p.head = trusted)

variable {p : Proof} {db : Store} {q : Bytes}

theorem count_positive (t : Tree) : 0 < t.count := by
  induction t with
  | entry => exact Nat.zero_lt_succ _
  | fork => rw [Tree.count]; omega

theorem header (fits : size db < 2^64) (ok : verify (commitment db) q p = true)
    (safe : ¬ Conflict p.frames (trace db q)) :
    p.version = 1 ∧ p.path = q ∧ p.count = size db ∧ p.answer.allowed q = true ∧
    p.valid = true ∧ StateRoot.hash p.node = StateRoot.hash (body db) := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨ver,path,bound⟩,allowed⟩,valid⟩,same⟩ := ok
  have eq := StateRoot.bind safe List.mem_cons_self List.mem_cons_self same
  obtain ⟨counts,top⟩ := root_inj bound fits eq
  exact ⟨ver,path,counts,allowed,valid,top⟩

theorem populated {t : Tree} {k v : Word}
    (proof : p.valid = true) (leafAt : p.answer.anchor p.path = some (k,v))
    (top : StateRoot.hash p.node = StateRoot.hash t.node)
    (safe : ¬ Conflict (StateTree.frames k v p.steps) (t.trace (key p.path))) :
    0 < p.count ∧ (p.count = 1 ↔ p.steps = []) ∧ p.steps.length ≤ 256 ∧
    canonical k 0 p.steps = true ∧ key (t.terminal (key p.path)).1 = k ∧
    value (t.terminal (key p.path)).2 = v := by
  simp only [Proof.valid,leafAt,Bool.and_eq_true,decide_eq_true_eq] at proof
  obtain ⟨⟨⟨nz,one,bound⟩,canon⟩,directions⟩ := proof
  simp only [Proof.node,leafAt] at top
  exact ⟨nz,one,bound,canon,descend top directions safe⟩

theorem sound (fits : size db < 2^64) (ok : verify (commitment db) q p = true)
    (safe : ¬ Conflict p.frames (trace db q)) :
    p.answer.result = read db q := by
  obtain ⟨_,rfl,count,allowed,valid,top⟩ := header fits ok safe
  cases db with
  | none =>
    cases h : p.answer <;>
      simp only [Proof.valid,h,Answer.anchor,count,size,
        Bool.and_eq_true,decide_eq_true_eq] at valid ⊢
    · exact False.elim (Nat.lt_irrefl 0 valid.1.1.1)
    · exact False.elim (Nat.lt_irrefl 0 valid.1.1.1)
    · rfl
  | some t =>
    have bodyEq : StateRoot.hash p.node = StateRoot.hash t.node := top
    have sub : t.trace (key p.path) ⊆ trace (some t) p.path :=
      List.subset_cons_of_subset _ (List.Subset.refl _)
    cases h : p.answer with
    | vacant =>
      simp only [Proof.valid,h,Answer.anchor,count,size,decide_eq_true_eq] at valid
      exact False.elim ((Nat.ne_of_gt (count_positive t)) valid.1)
    | other k v =>
      have leafAt : p.answer.anchor p.path = some (k,v) := by rw [h]; rfl
      have kept : StateTree.frames k v p.steps ⊆ p.frames := by
        rw [Proof.frames,h]
        exact List.subset_cons_of_subset _ (List.Subset.refl _)
      have result := populated valid leafAt bodyEq (restrict safe kept sub)
      have wrong := result.2.2.2.2.1
      simp only [h,Answer.allowed,decide_eq_true_eq] at allowed
      have diff : (t.terminal (key p.path)).1 ≠ p.path := fun eq =>
        allowed (wrong.symm.trans (congrArg key eq))
      change none = t.read p.path
      simp only [Tree.read,ite_eq_right diff]
    | found x =>
      have leafAt : p.answer.anchor p.path = some (key p.path,value x) := by rw [h]; rfl
      have kept : keyFrame p.path :: valueFrame x ::
          StateTree.frames (key p.path) (value x) p.steps ⊆ p.frames := by
        rw [Proof.frames,h]
        exact List.subset_cons_of_subset _ (List.Subset.refl _)
      have small := restrict safe kept sub
      have tail := restrict small
        (List.subset_cons_of_subset _ (List.subset_cons_of_subset _ (List.Subset.refl _)))
        (List.Subset.refl _)
      obtain ⟨_,_,_,_,k,v⟩ := populated valid leafAt bodyEq tail
      obtain ⟨atKey,atValue⟩ := terminal_frames t (key p.path)
      have path := key_inj (StateRoot.bind small List.mem_cons_self atKey k.symm)
      have bytes := value_inj (StateRoot.bind small
        (List.mem_cons_of_mem _ List.mem_cons_self) atValue v.symm)
      change some x = t.read p.path
      simp only [Tree.read,ite_eq_left path.symm,bytes]

theorem discrepancy (fits : size db < 2^64) (ok : verify (commitment db) q p = true)
    (wrong : p.answer.result ≠ read db q) :
    ∃ x ∈ p.frames, ∃ y ∈ trace db q, x ≠ y ∧
      (PayloadHash.digest x = PayloadHash.digest y ∨
        DetachedSigning.LastBit (PayloadHash.digest x) (PayloadHash.digest y)) := by
  have bad : Conflict p.frames (trace db q) := Classical.byContradiction fun h =>
    wrong (sound fits ok h)
  obtain ⟨x,a,y,b,diff,same⟩ := bad
  exact ⟨x,a,y,b,diff,marked_collision same⟩

end SoraSwap.StatePoint
