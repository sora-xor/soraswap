/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StatePoint

/-! Point operations ordered as executed by CoreHost. Payloads are the
    stored bytes, without the syscall's outer TLV. Overlay deletion is
    distinct from a cache miss and a stored zero-length byte string. -/
namespace SoraSwap.StateJournal
open StateRoot (Bytes Word Conflict)
open StatePoint (Store Proof)

inductive Event where
  | get (path : Bytes) (result : Option Bytes)
  | set (path value : Bytes)
  | delete (path : Bytes)
  | has (path : Bytes) (present : Bool)
  | len (path : Bytes) (size : Option Nat)
  | payment
  deriving DecidableEq

abbrev Image := Bytes → Option Bytes
abbrev Sparse := Bytes → Option (Option Bytes)

def Event.write : Event → Option (Bytes × Option Bytes)
  | .set k v => some (k,some v)
  | .delete k => some (k,none)
  | _ => none

def Event.query : Event → Option Bytes
  | .get k _ | .has k _ | .len k _ => some k
  | _ => none

def update {α : Type} (f : Bytes → α) (k : Bytes) (v : α) (x : Bytes) := if x = k then v else f x

def apply (s : Image) (e : Event) : Image :=
  match e.write with
  | none => s
  | some (k,v) => update s k v

def stage (s : Sparse) (e : Event) : Sparse :=
  match e.write with
  | none => s
  | some (k,v) => update s k (some v)

def check (s : Sparse) : Event → Bool
  | .get k seen => decide (s k = some seen)
  | .has k present => (s k).any fun v => decide (v.isSome = present)
  | .len k len => (s k).any fun v => decide (v.map List.length = len)
  | _ => true

def holds (s : Image) : Event → Prop
  | .get k seen => s k = seen
  | .has k present => (s k).isSome = present
  | .len k len => (s k).map List.length = len
  | _ => True

def run (s : Sparse) : List Event → Bool
  | [] => true
  | e :: es => check s e && run (stage s e) es

def Valid (s : Image) (es : List Event) :=
  ∀ before e after, es = before ++ e :: after → holds (before.foldl apply s) e

def Extends (s : Sparse) (t : Image) := ∀ k v, s k = some v → t k = v

variable {s : Sparse} {t : Image} {e : Event} {es : List Event}
  {db : Store} {root : Word} {ps : List Proof} {k : Bytes} {v : Option Bytes}

theorem staged (agree : Extends s t) (e : Event) : Extends (stage s e) (apply t e) := by
  intro path value
  unfold stage apply
  cases e.write with
  | none => exact agree path value
  | some p =>
    obtain ⟨addr,x⟩ := p
    by_cases h : path = addr
    · simp [update,h]
    · simpa only [update,ite_eq_right h] using agree path value

theorem checked (agree : Extends s t) (pass : check s e = true) : holds t e := by
  cases e with
  | get => exact agree _ _ (of_decide_eq_true pass)
  | has =>
    obtain ⟨x,seen,equal⟩ := (Option.any_eq_true _ _).mp pass
    rw [holds,agree _ _ seen]
    exact of_decide_eq_true equal
  | len =>
    obtain ⟨x,seen,equal⟩ := (Option.any_eq_true _ _).mp pass
    rw [holds,agree _ _ seen]
    exact of_decide_eq_true equal
  | _ => trivial

theorem replay (agree : Extends s t) (pass : run s es = true) : Valid t es := by
  intro before op after eq
  subst es
  induction before generalizing s t with
  | nil => exact checked agree (Bool.and_eq_true_iff.mp pass).1
  | cons x xs ih =>
    rw [List.foldl_cons]
    exact ih (staged agree x) (Bool.and_eq_true_iff.mp pass).2

/-- Only keys read before the first local write need proofs against
    the opening commitment. Preserve their first-query order. -/
def needed : List Event → List Bytes
  | [] => []
  | e :: more =>
    let tail := needed more
    match e with
    | .get k _ | .has k _ | .len k _ => k :: tail.filter (fun x => decide (x ≠ k))
    | .set k _ | .delete k => tail.filter (fun x => decide (x ≠ k))
    | .payment => tail

theorem unique (es : List Event) : (needed es).Nodup := by
  induction es with
  | nil => simp [needed]
  | cons e es ih =>
    have fresh (k : Bytes) : ((needed es).filter (fun x => !decide (x = k))).Nodup := ih.filter _
    cases e <;> simp [needed,List.nodup_cons,fresh,ih]

theorem necessary (pass : run s es = true) (used : k ∈ needed es) : (s k).isSome = true := by
  induction es generalizing s with
  | nil => contradiction
  | cons e es ih =>
    obtain ⟨hit,next⟩ := Bool.and_eq_true_iff.mp pass
    have known (path : Bytes) (mem : path ∈ needed es) (alias : path = k) :
        (stage s e path).isSome = true := by subst path; exact ih next mem
    clear ih
    cases e <;> simp only [needed,List.mem_cons,List.mem_filter,decide_eq_true_eq] at used
    case payment => exact known k used rfl
    case set | delete =>
      simpa [stage,Event.write,update,used.2] using known k used.1 rfl
    all_goals
      rcases used with rfl | ⟨mem,_⟩
      · simp only [check,Option.any_eq_true,decide_eq_true_eq] at hit
        first | rw [hit]; rfl | obtain ⟨x,h,_⟩ := hit; rw [h]; rfl
      · exact known _ mem rfl

def opening (ps : List Proof) : Sparse :=
  fun path => (ps.find? fun p => decide (p.path = path)).map fun p => p.answer.result

def verified (root : Word) (ps : List Proof) :=
  ps.all fun p => StatePoint.verify root p.path p

def accepts (root : Word) (ps : List Proof) (es : List Event) :=
  decide (ps.map Proof.path = needed es) && verified root ps && run (opening ps) es

def ConflictAt (db : Store) (ps : List Proof) :=
  ∃ p ∈ ps, Conflict p.frames (StatePoint.trace db p.path)

theorem opened (fits : StatePoint.size db < 2^64)
    (pass : verified (StatePoint.commitment db) ps = true) (safe : ¬ ConflictAt db ps) :
    Extends (opening ps) (StatePoint.read db) := by
  intro path value seen
  obtain ⟨p,found,rfl⟩ := Option.map_eq_some_iff.mp seen
  have mem := List.mem_of_find?_eq_some found
  have ok := List.all_eq_true.mp pass _ mem
  have reach := List.find?_some found
  have same : p.path = path := of_decide_eq_true reach
  rw [← same]
  exact (StatePoint.sound fits ok (fun hit => safe ⟨p,mem,hit⟩)).symm

theorem sound (fits : StatePoint.size db < 2^64)
    (pass : accepts (StatePoint.commitment db) ps es = true) (safe : ¬ ConflictAt db ps) :
    Valid (StatePoint.read db) es ∧ (ps.map Proof.path).Nodup ∧
      ∀ path, path ∈ ps.map Proof.path ↔ path ∈ needed es := by
  obtain ⟨both,played⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨shape,proofs⟩ := Bool.and_eq_true_iff.mp both
  rw [of_decide_eq_true shape]
  exact ⟨replay (opened fits proofs safe) played,unique es,fun _ => Iff.rfl⟩

end SoraSwap.StateJournal
