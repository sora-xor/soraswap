/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StateJournal

/-! Successful ordered comparison with CoreHost. None in the input is a
    rejection event (including an unsupported syscall or rollback). None
    in the cursor is irreversible, even if the caller retries the event. -/
namespace SoraSwap.StateCompare
open StateJournal (Event)
open StateRoot (Bytes)

def advance (expected : List Event) (cursor : Option Nat) (actual : Option Event) : Option Nat := do
  let i ← cursor
  let e ← actual
  if expected[i]? = some e then some (i+1) else none

def complete (expected : List Event) (actual : List (Option Event)) :=
  decide (actual.foldl (advance expected) (some 0) = some expected.length)

variable {es : List Event} {xs ys : List (Option Event)} {i : Nat}

theorem poisoned (es : List Event) (xs : List (Option Event)) :
    xs.foldl (advance es) none = none := by
  induction xs with
  | nil => rfl
  | cons e xs ih => exact ih

theorem suffix (bound : i ≤ es.length) :
    xs.foldl (advance es) (some i) = some es.length ↔ xs = (es.drop i).map some := by
  induction xs generalizing i with
  | nil =>
    simp [List.drop_eq_nil_iff]
    omega
  | cons x xs ih =>
    rw [List.foldl_cons]
    by_cases h : i < es.length
    · have cut := List.drop_eq_getElem_cons h
      rw [cut,List.map_cons]
      cases x with
      | none =>
        change xs.foldl _ none = _ ↔ _
        simp [poisoned]
      | some e =>
        by_cases same : es[i] = e
        · subst e
          have step : advance es (some i) (some es[i]) = some (i+1) := by
            simp [advance,List.getElem?_eq_getElem h]
          rw [step,ih h]
          simp
        · have step : advance es (some i) (some e) = none := by
            simp [advance,List.getElem?_eq_getElem h,same]
          rw [step,poisoned]
          simp [Ne.symm same]
    · have endAt : i = es.length := by omega
      subst i
      have step : advance es (some es.length) x = none := by cases x <;> simp [advance]
      rw [step,poisoned]
      simp

theorem exact : complete es xs = true ↔ xs = es.map some := by
  simpa [complete] using (suffix (xs := xs) (es := es) (Nat.zero_le _))

theorem invalid (es : List Event) (xs ys : List (Option Event)) :
    complete es (xs ++ none :: ys) = false := by
  rw [Bool.eq_false_iff,ne_eq,exact]
  intro eq
  have no : none ∈ es.map some := by rw [← eq]; simp
  simp at no

/-- Only a full read or a negative presence check supplies an input.
    A write updates the replay image without becoming a source read. -/
def point : Event → Option (Bytes × Option Bytes)
  | .get k v => some (k,v)
  | .has k false => some (k,none)
  | _ => none

def payments (es : List Event) := es.count .payment

def candidate (es : List Event) (event op : Nat) (path : Bytes) : Option (Option Bytes) := do
  let (k,v) ← point (← es[event]?)
  if k = path ∧ payments (es.take event) ≤ op ∧ op < payments es then some v else none

/-- A repeated read can be selected only if every admissible source
    before the payment agrees. This accepts pre-reset reads while refusing
    a choice between different values across loop iterations. -/
def sample (es : List Event) (event op : Nat) (path : Bytes) : Option (Option Bytes) := do
  let v ← candidate es event op path
  if (List.range es.length).all (fun i =>
      (candidate es i op path).all fun w => decide (w = v)) then some v else none

theorem determined {i j op : Nat} {k : Bytes} {v w : Option Bytes}
    (chosen : sample es i op k = some v) (other : candidate es j op k = some w) : w = v := by
  have inRange : j < es.length := by
    simp only [candidate,bind,Option.bind_eq_some_iff] at other
    obtain ⟨_,entry,_⟩ := other
    exact (List.getElem?_eq_some_iff.mp entry).choose
  simp only [sample,bind,Option.bind_eq_some_iff] at chosen
  obtain ⟨x,_,ok⟩ := chosen
  split at ok
  · rename_i agree
    cases ok
    have hit := List.all_eq_true.mp agree j (List.mem_range.mpr inRange)
    simpa only [other,Option.all_some,decide_eq_true_eq] using hit
  · contradiction

theorem selected {i op : Nat} {k : Bytes} {v : Option Bytes}
    (ok : sample es i op k = some v) : candidate es i op k = some v := by
  simp only [sample,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨x,hit,eq⟩ := ok
  split at eq
  · cases eq; exact hit
  · contradiction

theorem atPoint {s : StateJournal.Image} {e : Event} {k : Bytes} {v : Option Bytes}
    (yes : StateJournal.holds s e) (ok : point e = some (k,v)) :
    StateJournal.apply s e k = v ∧ e ≠ .payment := by
  cases e with
  | has a b =>
    cases b <;> simp [point] at ok
    obtain ⟨rfl,rfl⟩ := ok
    simpa [StateJournal.apply,Event.write] using (Option.isSome_eq_false_iff.mp yes)
  | get =>
    simp [point] at ok
    obtain ⟨rfl,rfl⟩ := ok
    simp_all [StateJournal.holds,StateJournal.apply,Event.write]
  | _ => simp [point] at ok

theorem sampled {s : StateJournal.Image} {event op : Nat} {k : Bytes} {v : Option Bytes}
    (valid : StateJournal.Valid s es) (ok : sample es event op k = some v) :
    ∃ before e after, es = before ++ e :: after ∧ before.length = event ∧ e ≠ .payment ∧
      payments before ≤ op ∧ op < payments es ∧ point e = some (k,v) ∧
      StateJournal.apply (before.foldl StateJournal.apply s) e k = v := by
  have ok := selected ok
  simp only [candidate,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨e,seen,⟨x,y⟩,what,hit⟩ := ok
  split at hit
  · rename_i h
    obtain ⟨rfl,early,bound⟩ := h
    cases hit
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp seen
    have eq : es = es.take event ++ es[event] :: es.drop (event+1) := by
      rw [← List.drop_eq_getElem_cons lt,List.take_append_drop]
    have whereAt := atPoint (valid _ _ _ eq) what
    exact ⟨_,_,_,eq,by simp [Nat.le_of_lt lt],whereAt.2,early,bound,what,whereAt.1⟩
  · contradiction

end SoraSwap.StateCompare
