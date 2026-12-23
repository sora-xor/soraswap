/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StateJournal

/-! Construct point proofs locally. A miss reveals only the terminal
    hashes and the branch path. Never convert out-of-range split bits
    modulo 256 when adapting a decoded MerkleMapProofStep. -/
namespace SoraSwap.StateOpening
open StateRoot (Bytes Word key value right)
open StateTree (Tree Step walk follows)
open StatePoint (Store Answer Proof)

structure RawStep where
  bit : UInt16
  shared : Word
  sibling : Word

def convert (s : RawStep) : Option Step :=
  if s.bit.toNat < 256 then some ⟨s.bit.toUInt8,s.shared,s.sibling⟩ else none

theorem converted {r : RawStep} {s : Step} (ok : convert r = some s) :
    r.bit.toNat = s.bit.toNat ∧ r.shared = s.shared ∧ r.sibling = s.sibling := by
  unfold convert at ok
  split at ok
  · rename_i bound
    cases ok
    simp [UInt16.toNat_toUInt8,Nat.mod_eq_of_lt bound]
  · contradiction

def route (q : Word) : Tree → List Step
  | .entry .. => []
  | .fork i w l r =>
    if right q i then ⟨i,w,StateRoot.hash l.node⟩ :: route q r
    else ⟨i,w,StateRoot.hash r.node⟩ :: route q l

def answer (q : Bytes) (x : Bytes × Bytes) : Answer :=
  if x.1 = q then .found x.2 else .other (key x.1) (value x.2)

def prove (q : Bytes) : Store → Proof
  | none => ⟨1,q,.vacant,0,[]⟩
  | some t => ⟨1,q,answer q (t.terminal (key q)),t.count,route (key q) t⟩

def openings (db : Store) (es : List StateJournal.Event) :=
  (StateJournal.needed es).map fun path => prove path db

theorem blinded {q path x : Bytes} (diff : path ≠ q) :
    answer q (path,x) = .other (key path) (value x) := by
  simp [answer,diff]

theorem correct (q : Bytes) (db : Store) :
    (prove q db).answer.result = StatePoint.read db q := by
  cases db with
  | none => rfl
  | some t =>
    change (answer q (t.terminal (key q))).result = t.read q
    simp only [answer,Tree.read]
    split <;> rfl

theorem names (db : Store) (es : List StateJournal.Event) :
    (openings db es).map Proof.path = StateJournal.needed es := by
  cases db <;> simp [openings,Function.comp_def,prove]

theorem back (q : Word) (t : Tree)
    (yes : follows q (key (t.terminal q).1) (route q t) = true) :
    walk (key (t.terminal q).1) (value (t.terminal q).2) (route q t) = t.node := by
  induction t with
  | entry => rfl
  | fork i w l r left rhs =>
    cases h : right q i <;>
      simp only [route,Tree.terminal,h,Bool.false_eq_true,ite_false,ite_true,follows,
        List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at yes ⊢
    · rw [walk,left yes.2,Step.join,← yes.1]
      rfl
    · rw [walk,rhs yes.2,Step.join,← yes.1]
      rfl

theorem rebuild (q : Bytes) (db : Store) (valid : (prove q db).valid = true) :
    (prove q db).node = StatePoint.body db := by
  cases db with
  | none => rfl
  | some t =>
    have anchor : (answer q (t.terminal (key q))).anchor q =
        some (key (t.terminal (key q)).1,value (t.terminal (key q)).2) := by
      unfold answer
      split
      · rename_i h
        simp only [Answer.anchor,h]
      · rfl
    simp only [prove,Proof.valid,anchor,Bool.and_eq_true,Proof.node,StatePoint.body] at valid ⊢
    exact back _ _ valid.2

theorem complete (q : Bytes) (db : Store) (fits : StatePoint.size db < 2^64)
    (allowed : (prove q db).answer.allowed q = true) (valid : (prove q db).valid = true) :
    StatePoint.verify (StatePoint.commitment db) q (prove q db) = true := by
  have hdr : (prove q db).version = 1 ∧ (prove q db).path = q ∧
      (prove q db).count = StatePoint.size db := by cases db <;> exact ⟨rfl,rfl,rfl⟩
  simp only [StatePoint.verify,hdr.1,hdr.2.1,hdr.2.2,fits,allowed,valid,Proof.head,
    rebuild q db valid,StatePoint.commitment]
  simp

end SoraSwap.StateOpening
