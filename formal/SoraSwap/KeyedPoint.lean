/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.KeyedRank

/-! Bind the supplied bare key and value to a ranked row. An absence
proof uses a different terminal key or the certified empty tree. -/
namespace SoraSwap.KeyedPoint
open KeyedWorld (Position Row World Tree Bound Frame Opening Routed root rows frames terminal)
open KeyedRank (Proof Path rank Safe authenticated)
open StateRoot (Bytes Word)

def query (p : Position) (v : Option Bytes) :=
  Frame.key p :: (v.toList.map fun x => Frame.value p.hash x)

def Trust (schema : Word) (db : World) (p : Position) (v : Option Bytes) (proof : Proof) :=
  Safe schema db p proof ∧ Bound (query p v) (frames schema db)

def answer (p : Position) (v : Option Bytes) (endAt : Option Opening) :=
  match endAt,v with
  | some x,some data => decide (x = (Row.mk p data).opening)
  | some x,none => decide (x.key ≠ p.hash)
  | none,x => x.isNone

def verify (schema expected : Word) (p : Position) (v : Option Bytes) (proof : Proof) :=
  (rank schema expected p proof).isSome && answer p v proof.terminal

def Exact (db : World) (p : Position) : Option Bytes → Prop
  | some v => Row.mk p v ∈ rows db
  | none => ∀ r ∈ rows db, r.pos ≠ p

variable {schema : Word} {db : World} {t : Tree} {p : Position} {v : Option Bytes}
  {r : Row} {proof : Proof} {u : Path} {x : Opening}

theorem stored (mem : r ∈ t.rows) :
    Frame.key r.pos ∈ t.frames ∧ Frame.value r.pos.hash r.data ∈ t.frames := by
  induction t with
  | leaf row =>
    cases List.mem_singleton.mp mem
    simp [Tree.frames]
  | node bit l rhs a b =>
    rcases List.mem_append.mp mem with h|h
    · obtain ⟨one,two⟩ := a h
      simp [Tree.frames,one,two]
    · obtain ⟨one,two⟩ := b h
      simp [Tree.frames,one,two]

theorem included (mem : r ∈ rows db) :
    Frame.key r.pos ∈ frames schema db ∧ Frame.value r.pos.hash r.data ∈ frames schema db := by
  cases db with
  | none => contradiction
  | some t =>
    obtain ⟨a,b⟩ := stored (t := t) mem
    exact ⟨List.mem_cons_of_mem _ a,List.mem_cons_of_mem _ b⟩

theorem boundary (pass : rank schema (root schema db) p proof = some u)
    (endAt : proof.terminal = some x) (key : x.key = p.hash)
    (safe : Trust schema db p v proof) :
    ∃ row, (rows db)[u.rank]? = some row ∧ row.pos = p ∧ row.opening = x := by
  have atRow := (authenticated pass safe.1).2
  cases db with
  | none =>
    have no : proof.terminal = none := atRow.1
    rw [no] at endAt
    contradiction
  | some t =>
    obtain ⟨opened,hit⟩ := atRow
    have eq := Option.some.inj (opened.symm.trans endAt)
    have same : Frame.key p = Frame.key (t.terminal p).pos :=
      safe.2 _ List.mem_cons_self _
        (List.mem_cons_of_mem _ (stored (List.mem_of_getElem? hit)).1)
        (key.symm.trans (congrArg Opening.key eq.symm))
    exact ⟨_,hit,(Frame.key.inj same).symm,eq⟩

theorem present {data : Bytes} (pass : rank schema (root schema db) p proof = some u)
    (endAt : proof.terminal = some (Row.mk p data).opening)
    (safe : Trust schema db p (some data) proof) :
    (rows db)[u.rank]? = some ⟨p,data⟩ := by
  obtain ⟨⟨pos,raw⟩,hit,rfl,opened⟩ := boundary pass endAt rfl safe
  have same : Frame.value pos.hash data = Frame.value pos.hash raw :=
    safe.2 _ (List.mem_cons_of_mem _ List.mem_cons_self) _
      (included (schema := schema) (List.mem_of_getElem? hit)).2 (congrArg Opening.value opened.symm)
  rw [← (Frame.value.inj same).2] at hit
  exact hit

theorem checked (well : Routed db) (safe : Trust schema db p v proof)
    (ok : verify schema (root schema db) p v proof = true) : Exact db p v := by
  obtain ⟨yes,valid⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨u,pass⟩ := Option.isSome_iff_exists.mp yes
  cases v with
  | some data =>
    cases eq : proof.terminal with
    | none => simp [answer,eq] at valid
    | some x =>
      simp [answer,eq] at valid
      exact List.mem_of_getElem? (present pass (eq.trans (congrArg some valid)) safe)
  | none =>
    intro row mem same
    have atRow := (authenticated pass safe.1).2
    cases db with
    | none => contradiction
    | some t =>
      have hit := terminal (well t rfl) mem
      rw [same] at hit
      rw [atRow.1,hit] at valid
      simp [answer,Row.opening,same] at valid

end SoraSwap.KeyedPoint
