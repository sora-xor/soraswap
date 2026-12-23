/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRouteMirror
import SoraSwap.CodeRouteRecordHistory

/-!
Use one stable state for both trader reads. Absent map entries differ
from stored zeros. Model signed query indices, with arbitrary preexisting
data at negative indices. A successful writer always chooses a positive ID.
Owner and head are initialized. Typed host decoding and storage addressing
are assumed faithful, as for the writer.
-/
namespace SoraSwap.CodeRouteMirror
open CodeImage (File)
open CodeRouteRecord (Store Cell Input Action atID head row commit receipt writes applyWrites)

structure Snapshot where
  state : Store
  present : Cell → Bool
  negative : Nat → Nat → Option Nat

def get (q : Snapshot) (id : Int) (name : Nat) : Option Nat :=
  match id with
  | .ofNat n =>
    let c := atID name n
    if q.present c then some (q.state c) else none
  | .negSucc n => q.negative n name

def fallback (q : Snapshot) : Fallback → Option Nat
  | .scalar k => some (q.state ⟨k,none⟩)
  | .literal 6 | .literal 29 => some 0
  | _ => none

def value (q : Snapshot) (id : Int) : Term → Option Nat
  | .scalar k => some (q.state ⟨k,none⟩)
  | .selected k alt =>
    match get q id k with
    | some v => some v
    | none => fallback q alt

inductive Result where
  | abort (code : Nat)
  | returned (words : List Nat)
  deriving DecidableEq, Repr

def readHead (f : File) (q : Snapshot) : Option (List Nat) := do
  (← extractHead f).mapM (value q 0)

def readRow (f : File) (q : Snapshot) (id : Int) : Option Result := do
  let terms ← extract f
  if (get q id 21).isNone then return .abort 14
  return .returned (← terms.mapM (value q id))

def words (i : Input) := i.arguments ++ [i.height]

def publicRow (q : Snapshot) (id : Int) : Option Input :=
  (get q id 21).map fun trader =>
    ⟨trader,(get q id 22).getD 0,(get q id 23).getD 0,(get q id 25).getD 0,
      (get q id 26).getD 0,(get q id 27).getD 0⟩

def answer : Option Input → Result
  | none => .abort 14
  | some i => .returned (words i)

variable {f g : File}

theorem Bound.guardPaths (ok : Bound f) :
    (∃ s, trace f mirror false 42 50 mirror.root initial = some s ∧
      s.log.reverse = lookup 21 ++ [.publish 2] ∧
      CodeFlow.instruction (CodeImage.text f) 42 = .host 4 ∧
      s.reg 10 = .published 2 ∧ s.reg 11 = .immediate 14) ∧
    (∃ s, trace f mirror true 416 50 mirror.root initial = some s ∧
      s.log.reverse = lookup 21) := by
  have h := ok.row
  simp only [extract,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,guarded,_⟩ := h
  simp [guardEntry,guard,Option.bind_eq_some_iff] at guarded
  obtain ⟨_,a,fail,⟨log,aborted⟩,_,_,b,pass,reads,_⟩ := guarded
  exact ⟨⟨a,fail,by simp [log],aborted⟩,⟨b,pass,reads⟩⟩

theorem Bound.counter (ok : Bound f) (q : Snapshot) :
    readHead f q = some [q.state CodeRouteRecord.head] := by
  rw [readHead,ok.head]
  rfl

theorem zero (q : Snapshot) (id : Int) (k : Nat) (tag : Nat) (h : tag = 6 ∨ tag = 29) :
    value q id (.selected k (.literal tag)) = some ((get q id k).getD 0) := by
  rcases h with rfl | rfl <;> rw [value] <;> cases get q id k <;> rfl

theorem Bound.exact (ok : Bound f) (q : Snapshot) (id : Int) :
    readRow f q id = some (answer (publicRow q id)) := by
  rw [readRow,ok.row]
  cases h : get q id 21 with
  | none => simp [h,publicRow,answer]
  | some trader =>
    have choice : value q id (.selected 21 (.scalar 0)) = some trader := by
      simp [value,h]
    simp [h,publicRow,answer,expected,choice,zero q id _ 6 (.inl rfl),
      zero q id _ 29 (.inr rfl),words,Input.arguments]

theorem Bound.missing (ok : Bound f) (q : Snapshot) (id : Int) :
    readRow f q id = some (.abort 14) ↔ get q id 21 = none := by
  rw [ok.exact]
  cases h : get q id 21 <;> simp [publicRow,h,answer]

theorem answer_eq (i j : Option Input) : answer i = answer j ↔ i = j := by
  cases i with
  | none => cases j <;> simp [answer]
  | some i =>
    cases j with
    | none => simp [answer]
    | some j =>
      cases i
      cases j
      simp [answer,words,Input.arguments]

/-- Equality of the returned values, including the missing-row error.
    The request itself and transaction metadata are outside this observer. -/
theorem Bound.disclosure (ok : Bound f) (other : Bound g) (q r : Snapshot) (id j : Int) :
    readRow f q id = readRow g r j ↔ publicRow q id = publicRow r j := by
  rw [ok.exact,other.exact,Option.some.injEq,answer_eq]

theorem Bound.independent (ok : Bound f) (state : Privacy.Secrets → Snapshot)
    (id : Privacy.Secrets → Int) :
    (∀ a b, readRow f (state a) (id a) = readRow f (state b) (id b)) ↔
    (∀ a b, publicRow (state a) (id a) = publicRow (state b) (id b)) := by
  simp only [ok.disclosure ok]

theorem Bound.headIndependent (ok : Bound f) (state : Privacy.Secrets → Snapshot) :
    (∀ a b, readHead f (state a) = readHead f (state b)) ↔
    (∀ a b, (state a).state CodeRouteRecord.head = (state b).state CodeRouteRecord.head) := by
  simp [ok.counter]

def update (q : Snapshot) (xs : List Action) : Snapshot :=
  ⟨applyWrites q.state xs,fun c => (writes xs c).isSome || q.present c,q.negative⟩

def add (q : Snapshot) (i : Input) := update q (receipt q.state i)

def Complete (q : Snapshot) (n : Nat) :=
  ∀ k ∈ [21,22,23,25,26,27], q.present (atID k n) = true

theorem Complete.exact {q : Snapshot} {n : Nat} (h : Complete q n) :
    publicRow q (.ofNat n) = some (row q.state n) := by
  simp [publicRow,get,h 21 (by decide),h 22 (by decide),h 23 (by decide),
    h 25 (by decide),h 26 (by decide),h 27 (by decide),row]

theorem complete (q : Snapshot) (i : Input) :
    Complete (add q i) (q.state head + 1) := by
  intro k mem
  have written := (CodeRouteRecord.inserted q.state i (atID k (q.state head + 1))).mpr
    (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun x => atID x (q.state head + 1)) mem))
  simp [add,update,written]

theorem Complete.keep {q : Snapshot} {n : Nat} (h : Complete q n) (xs : List Input) :
    Complete (xs.foldl add q) n := by
  induction xs generalizing q with
  | nil => exact h
  | cons i rest ih =>
    rw [List.foldl_cons]
    apply ih
    intro k member
    simp [add,update,h k member]

theorem state_after (q : Snapshot) (xs : List Input) :
    (xs.foldl add q).state = xs.foldl commit q.state := by
  induction xs generalizing q with
  | nil => rfl
  | cons i rest ih => rw [List.foldl_cons,ih,List.foldl_cons]; rfl

theorem log_after (q : Snapshot) (xs : List Input) :
    (CodeRouteRecord.receipts q.state xs).foldl update q = xs.foldl add q := by
  induction xs generalizing q with
  | nil => rfl
  | cons i rest ih =>
    rw [CodeRouteRecord.receipts,List.foldl_cons,List.foldl_cons]
    exact ih (add q i)

/-- Execute the checked writer, then apply its exact list of writes,
    preserving presence separately from stored numeric values. -/
def written (f : File) (q : Snapshot) (xs : List Input) :=
  (CodeRouteRecord.observe f q.state xs).map (fun log => log.foldl update q)

theorem fromLog (writer : CodeRouteRecord.Checked f) (q : Snapshot) (xs : List Input) :
    written f q xs = some (xs.foldl add q) := by
  simp only [written,CodeRouteRecord.observe,writer.replay,Option.map_some,log_after]

theorem Bound.headAfter (ok : Bound f) (writer : CodeRouteRecord.Checked f)
    (q : Snapshot) (xs : List Input) :
    (written f q xs).bind (readHead f) = some [q.state CodeRouteRecord.head + xs.length] := by
  rw [fromLog writer,Option.bind_some,ok.counter,state_after,CodeRouteRecord.serial_head]

theorem Bound.readBack (ok : Bound f) (writer : CodeRouteRecord.Checked f)
    (q : Snapshot) (before after : List Input) (i : Input) :
    (written f q (before ++ i :: after)).bind
      (fun t => readRow f t (.ofNat (q.state CodeRouteRecord.head + before.length + 1))) =
        some (.returned (words i)) := by
  have prior := CodeRouteRecord.serial_head q.state before
  have all := (complete (before.foldl add q) i).keep after
  rw [state_after,prior] at all
  have retained := writer.retained q.state before after i
  rw [writer.replay,Option.map_some,Option.some.injEq,List.foldl_append,List.foldl_cons] at retained
  rw [fromLog writer,Option.bind_some,ok.exact,List.foldl_append,List.foldl_cons,all.exact]
  rw [state_after]
  change some (answer (some (CodeRouteRecord.row (after.foldl commit
    (commit (before.foldl add q).state i)) _))) = _
  rw [state_after,retained]
  rfl

end SoraSwap.CodeRouteMirror
