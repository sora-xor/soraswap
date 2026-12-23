/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRoutePosted

/-!
Characterize every signed query index, including the missing-row error,
across a sequence of writes. No constraints on the initial rows or
their presence bits are needed for the frame property. A separate
freshness condition rules out preexisting trader cells above the head.
-/
namespace SoraSwap.CodeRouteInterval
open CodeRouteRecord (Input head atID)
open CodeRouteMirror (Snapshot add written readRow publicRow get words Result)
open CodeRouteBundle (Checked)
open CodePolicy (Loaded)

def Inside (s : Snapshot) (count : Nat) (id : Int) : Prop :=
  (s.state head : Int) < id ∧ id ≤ (s.state head : Int) + count

def Fresh (s : Snapshot) : Prop :=
  ∀ id : Int, (s.state head : Int) < id → get s id 21 = none

theorem unchanged (s : Snapshot) (i : Input) (id : Int)
    (away : id ≠ (s.state head : Int) + 1) (k : Nat) :
    get (add s i) id k = get s id k := by
  cases id with
  | negSucc => rfl
  | ofNat n =>
    change (n : Int) ≠ _ at away
    have ne : n ≠ s.state head + 1 := by omega
    have far : atID k n ∉ CodeRouteRecord.changed (s.state head + 1) := by
      unfold head at ne
      simp [atID,CodeRouteRecord.changed,head,ne]
    have blank := mt (CodeRouteRecord.inserted s.state i (atID k n)).mp far
    simp [CodeRouteMirror.get,add,CodeRouteMirror.update,CodeRouteRecord.applyWrites,
      show CodeRouteRecord.writes (CodeRouteRecord.receipt s.state i) (atID k n) = none
      from by simpa using blank]

theorem outside (s : Snapshot) (xs : List Input) (id : Int) (away : ¬Inside s xs.length id)
    (k : Nat) : get (xs.foldl add s) id k = get s id k := by
  induction xs generalizing s with
  | nil => rfl
  | cons i rest ih =>
    have next : (add s i).state head = s.state head + 1 := rfl
    simp only [Inside,List.length_cons] at away
    rw [List.foldl_cons,ih,unchanged s i id (by omega)]
    unfold Inside
    omega

theorem Fresh.after {s : Snapshot} (fresh : Fresh s) (xs : List Input) :
    Fresh (xs.foldl add s) := by
  intro id gt
  rw [CodeRouteMirror.state_after,CodeRouteRecord.serial_head] at gt
  rw [outside s xs id (by unfold Inside; omega),fresh id (by omega)]

variable {x : Loaded} {hash : CodeTargets.Hash} {dir : CodeTargets.Directory}

def lookup (x : Loaded) (s : Snapshot) (xs : List Input) (id : Int) :=
  (written x.file s xs).bind (fun t => readRow x.file t id)

theorem frame (ok : Checked x hash dir) (s : Snapshot) (xs : List Input) (id : Int)
    (away : ¬Inside s xs.length id) :
    lookup x s xs id = readRow x.file s id := by
  rw [lookup,CodeRouteMirror.fromLog ok.history,Option.bind_some,
    ok.mirrors.bound.disclosure ok.mirrors.bound]
  simp only [publicRow,outside s xs id away]

theorem insideIndex {s : Snapshot} {count : Nat} {id : Int} (h : Inside s count id) :
    ∃ k : Nat, k < count ∧ id = ↑(s.state head + k + 1) := by
  unfold Inside at h
  exact ⟨(id - s.state head - 1).toNat,by omega,by omega⟩

theorem found (ok : Checked x hash dir) {s : Snapshot} {xs : List Input} {id : Int}
    (within : Inside s xs.length id) :
    ∃ before i after, xs = before ++ i :: after ∧
      id = ↑(s.state head + before.length + 1) ∧
      lookup x s xs id = some (.returned (words i)) := by
  obtain ⟨k,lt,rfl⟩ := insideIndex within
  have eq := List.take_append_drop k xs
  rw [List.drop_eq_getElem_cons lt] at eq
  have len : (xs.take k).length = k := by simp [Nat.min_eq_left (Nat.le_of_lt lt)]
  refine ⟨xs.take k,xs[k],xs.drop (k+1),eq.symm,by rw [len],?_⟩
  have out := ok.mirrors.bound.readBack ok.history s (xs.take k) (xs.drop (k+1)) xs[k]
  rw [eq,len] at out
  exact out

theorem freshRead (ok : Checked x hash dir) {s : Snapshot} (fresh : Fresh s)
    (xs : List Input) (id : Int) (above : (s.state head : Int) < id) :
    (∃ data, lookup x s xs id = some (.returned data)) ↔ Inside s xs.length id := by
  constructor
  · rintro ⟨data,h⟩
    apply Classical.byContradiction
    intro away
    rw [frame ok s xs id away,(ok.mirrors.bound.missing s id).mpr (fresh id above)] at h
    cases h
  · intro within
    obtain ⟨_,i,_,_,_,hit⟩ := found ok within
    exact ⟨words i,hit⟩

end SoraSwap.CodeRouteInterval
