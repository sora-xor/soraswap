/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.KeyedWorld

/-! Check an ordered keyed-State lookup path. Reconstruct from the
terminal toward the root and count every skipped left subtree. -/
namespace SoraSwap.KeyedRank
open KeyedWorld (Position Opening Row Summary Tree Frame World digest branch empty
  commitment root top frames rows Bound restrict count)
open StateRoot (Bytes Word)

structure Step where
  bit : UInt32
  sibling : Summary

structure Proof where
  terminal : Option Opening
  steps : List Step

structure Path where
  top : Summary
  rank : Nat
  frames : List Frame

def start : Option Opening → Path
  | none => ⟨empty,0,[]⟩
  | some x => ⟨x.summary,0,[.leaf x]⟩

def extend (p : Position) (s : Step) (child : Path) : Path :=
  if p.right s.bit then
    ⟨branch s.bit s.sibling child.top,s.sibling.count + child.rank,
      .branch s.bit s.sibling child.top :: child.frames⟩
  else
    ⟨branch s.bit child.top s.sibling,child.rank,
      .branch s.bit child.top s.sibling :: child.frames⟩

def build (p : Position) (o : Option Opening) : Nat → List Step → Option Path
  | _,[] => some (start o)
  | lo,s::ss => do
    guard (lo ≤ s.bit.toNat)
    let u ← build p o (s.bit.toNat+1) ss
    guard (0 < u.top.count ∧ 0 < s.sibling.count ∧ u.top.count + s.sibling.count < 2^64)
    return extend p s u

def rank (schema expected : Word) (p : Position) (proof : Proof) : Option Path := do
  guard p.valid
  let u ← build p proof.terminal 0 proof.steps
  guard (commitment schema u.top = expected)
  return u

def anchored (schema : Word) (db : World) (u : Path) :=
  Bound (.root schema u.top :: u.frames) (frames schema db)

def Safe (schema : Word) (db : World) (p : Position) (proof : Proof) :=
  ∀ u, rank schema (root schema db) p proof = some u → anchored schema db u

variable {p : Position} {o : Option Opening} {lo : Nat} {ss : List Step} {u : Path}
  {t : Tree} {schema : Word} {db : World} {proof : Proof}

theorem vacant (ok : build p o lo ss = some u) (noneAt : u.top.count = 0) :
    o = none ∧ ss = [] ∧ u.rank = 0 := by
  cases ss with
  | nil =>
    cases Option.some.inj ok
    cases o with
    | none => exact ⟨rfl,rfl,rfl⟩
    | some x => exact False.elim (Nat.succ_ne_zero 0 noneAt)
  | cons s ss =>
    simp only [build,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨_,_,v,_,_,positive,rfl⟩ := ok
    simp [guard] at positive
    unfold extend at noneAt
    split at noneAt <;> simp only [branch] at noneAt <;> omega

theorem descend (ok : build p o lo ss = some u) (eq : u.top = t.summary)
    (bound : Bound u.frames t.frames) :
    o = some (t.terminal p).opening ∧ t.rows[u.rank]? = some (t.terminal p) := by
  induction ss generalizing t lo u with
  | nil =>
    cases Option.some.inj ok
    cases o with
    | none =>
      have clash := congrArg Summary.count eq
      exact False.elim ((Nat.ne_of_gt (count t).2) clash.symm)
    | some x =>
      cases t with
      | leaf r =>
        have link : Frame.leaf x = Frame.leaf r.opening :=
          bound _ List.mem_cons_self _ List.mem_cons_self (congrArg Summary.digest eq)
        exact ⟨congrArg some (Frame.leaf.inj link),rfl⟩
      | node bit l r =>
        have link : Frame.leaf x = Frame.branch bit l.summary r.summary :=
          bound _ List.mem_cons_self _ List.mem_cons_self (congrArg Summary.digest eq)
        contradiction
  | cons s ss ih =>
    simp only [build,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨_,_,v,child,_,_,rfl⟩ := ok
    unfold extend at eq bound ⊢
    split at eq <;> rename_i go
    · simp only [go,ite_true] at bound ⊢
      cases t with
      | leaf r =>
        have link : Frame.branch s.bit s.sibling v.top = Frame.leaf r.opening :=
          bound _ List.mem_cons_self _ List.mem_cons_self (congrArg Summary.digest eq)
        contradiction
      | node bit l r =>
        have link : Frame.branch s.bit s.sibling v.top = Frame.branch bit l.summary r.summary :=
          bound _ List.mem_cons_self _ List.mem_cons_self (congrArg Summary.digest eq)
        obtain ⟨rfl,hLeft,hRight⟩ := Frame.branch.inj link
        have small := restrict bound (List.subset_cons_of_subset _ (List.Subset.refl v.frames))
          (List.subset_cons_of_subset _ (List.subset_append_right l.frames r.frames))
        obtain ⟨atEnd,atRank⟩ := ih child hRight small
        simp only [Tree.terminal,go,ite_true,Tree.rows,hLeft,(count l).1,
          List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
        exact ⟨atEnd,atRank⟩
    · simp only [ite_eq_right go] at bound ⊢
      cases t with
      | leaf r =>
        have link : Frame.branch s.bit v.top s.sibling = Frame.leaf r.opening :=
          bound _ List.mem_cons_self _ List.mem_cons_self (congrArg Summary.digest eq)
        contradiction
      | node bit l r =>
        have link : Frame.branch s.bit v.top s.sibling = Frame.branch bit l.summary r.summary :=
          bound _ List.mem_cons_self _ List.mem_cons_self (congrArg Summary.digest eq)
        obtain ⟨rfl,hLeft,_⟩ := Frame.branch.inj link
        have small := restrict bound (List.subset_cons_of_subset _ (List.Subset.refl v.frames))
          (List.subset_cons_of_subset _ (List.subset_append_left l.frames r.frames))
        obtain ⟨atEnd,atRank⟩ := ih child hLeft small
        have lt := (List.getElem?_eq_some_iff.mp atRank).choose
        simp only [Tree.terminal,ite_eq_right go,Tree.rows,List.getElem?_append_left lt]
        exact ⟨atEnd,atRank⟩

theorem authenticated (pass : rank schema (root schema db) p proof = some u)
    (safe : Safe schema db p proof) :
    u.top.count = (rows db).length ∧
    match db with
    | none => proof.terminal = none ∧ u.rank = 0
    | some t => proof.terminal = some (t.terminal p).opening ∧
        t.rows[u.rank]? = some (t.terminal p) := by
  have bound := safe u pass
  simp only [rank,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at pass
  obtain ⟨_,_,v,built,_,same,rfl⟩ := pass
  simp [guard] at same
  have equal : Frame.root schema v.top = Frame.root schema (top db) :=
    bound _ List.mem_cons_self _ List.mem_cons_self same
  have head := (Frame.root.inj equal).2
  refine ⟨(congrArg Summary.count head).trans (KeyedWorld.cardinality db),?_⟩
  cases db with
  | none =>
    obtain ⟨a,_,b⟩ := vacant built (congrArg Summary.count head)
    exact ⟨a,b⟩
  | some t =>
    exact descend built head (restrict bound (List.subset_cons_of_subset _ (List.Subset.refl _))
      (List.subset_cons_of_subset _ (List.Subset.refl _)))

end SoraSwap.KeyedRank
