/- SPDX-License-Identifier: Apache-2.0 -/
import Std

/-!
The opaque import interface retains the ordered effects before each call.
A universally quantified scalar accumulator distinguishes finite histories.
The receiver check must also account for *both* sides of a guarded join.
-/
namespace SoraSwap.ImportHistory

section Trace
variable {α : Type} [DecidableEq α]

/-- One interpretation of the otherwise uninterpreted queue operations.
    Zero is absorbing. A matching prefix of length i reaches state i+1. -/
def test (ref : List α) : Nat → α → Nat
  | 0, _ => 0
  | i+1, x => if ref[i]? = some x then i+2 else 0

private theorem dead (ref xs : List α) : xs.foldl (test ref) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem recognize (seen rest xs : List α) :
    xs.foldl (test (seen ++ rest)) (seen.length + 1) = (seen ++ rest).length + 1 ↔
      xs = rest := by
  induction xs generalizing seen rest with
  | nil => cases rest <;> simp
  | cons x xs ih =>
    rw [List.foldl_cons,test,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    cases rest with
    | nil => simp [dead]
    | cons y ys =>
      by_cases eq : y = x
      · subst y
        have step := ih (seen ++ [x]) ys
        simpa [List.append_assoc] using step
      · simp [eq,Ne.symm eq,dead]

/-- No injectivity axiom about a fixed hash. The hypothesis ranges over
    every interpretation, on a fixed pair of histories. -/
theorem separate (xs ys : List α)
    (same : ∀ f : Nat → α → Nat, xs.foldl f 1 = ys.foldl f 1) :
    xs = ys := by
  apply (recognize [] ys xs).mp
  exact (same (test ys)).trans ((recognize [] ys ys).mpr rfl)

theorem integer_queue (xs ys : List α)
    (same : ∀ f : Int → α → Int, xs.foldl f 1 = ys.foldl f 1) :
    xs = ys := by
  apply separate
  intro f
  let lift := fun (i : Int) (x : α) => Int.ofNat (f i.toNat x)
  have follows (zs : List α) (k : Nat) :
      zs.foldl lift (Int.ofNat k) = Int.ofNat (zs.foldl f k) := by
    induction zs generalizing k with
    | nil => rfl
    | cons z zs ih => exact ih (f k z)
  have h := same lift
  change xs.foldl lift (Int.ofNat 1) = ys.foldl lift (Int.ofNat 1) at h
  rw [follows,follows] at h
  exact Int.ofNat.inj h

end Trace

/-- These identifiers stand for the checked code hash and address term.
    Actual addresses may alias. Identical terms must denote equal values. -/
structure Target where
  code : Nat
  address : Nat
  deriving DecidableEq

structure Request where
  target : Target
  ordinal : Nat
  view : Bool
  arguments : List Int
  deriving DecidableEq

inductive Effect where
  | transfer (src dest asset units : Int)
  | direct (label : Nat) (args : List Int)
  | child (req : Request)
  deriving DecidableEq

inductive Receiver where
  | empty
  | only (target : Target)
  | closed
  deriving DecidableEq

def meet (a d : Receiver) : Receiver :=
  if a = d ∨ d = .empty then a else if a = .empty then d else .closed

def compatible (t : Target) (r : Receiver) := r = .empty ∨ r = .only t

theorem meet_iff (t : Target) (a d : Receiver) :
    compatible t (meet a d) ↔ compatible t a ∧ compatible t d := by
  unfold meet compatible
  split
  · grind
  · split <;> grind

structure Summary where
  ordinary : Bool
  receiver : Receiver
  deriving DecidableEq

def start : Summary := ⟨true,.empty⟩

def add (prior : Summary) : Effect → Summary
  | .transfer .. => ⟨prior.ordinary,.closed⟩
  | .direct .. => ⟨false,.closed⟩
  | .child req => ⟨prior.ordinary && req.view,meet prior.receiver (.only req.target)⟩

def join (a d : Summary) : Summary :=
  ⟨a.ordinary && d.ordinary,meet a.receiver d.receiver⟩

def admits (prior : Summary) (t : Target) : Prop :=
  prior.ordinary = true ∨ prior.receiver = .only t

def ordinary : Effect → Prop
  | .transfer .. => True
  | .direct .. => False
  | .child req => req.view = true

def single (t : Target) : Effect → Prop
  | .child req => req.target = t
  | _ => False

/-- Every prior event on any symbolic arm, even an ignored view. -/
inductive History where
  | start
  | append (prior : History) (effect : Effect)
  | branch (guard : Nat) (yes no : History)

def summary : History → Summary
  | .start => start
  | .append h e => add (summary h) e
  | .branch _ a d => join (summary a) (summary d)

def all (p : Effect → Prop) : History → Prop
  | .start => True
  | .append h e => all p h ∧ p e
  | .branch _ a d => all p a ∧ all p d

def select (env : Nat → Bool) : History → List Effect
  | .start => []
  | .append h e => select env h ++ [e]
  | .branch g a d => if env g then select env a else select env d

theorem ordinary_iff (h : History) : (summary h).ordinary = true ↔ all ordinary h := by
  induction h with
  | start => simp [summary,start,all]
  | append _ e ih => cases e <;> simp [summary,all,add,ordinary,ih]
  | branch _ _ _ a d => simp [summary,all,join,a,d]

theorem receiver_iff (h : History) (t : Target) :
    compatible t (summary h).receiver ↔ all (single t) h := by
  induction h with
  | start => simp [summary,start,all,compatible]
  | append _ e ih =>
    cases e with
    | child req => simp [summary,all,add,meet_iff,ih,single,show
        compatible t (.only req.target) ↔ req.target = t by simp [compatible]]
    | _ => simp [summary,all,add,compatible,single]
  | branch _ _ _ a d => simp [summary,all,join,meet_iff,a,d]

theorem empty_ordinary (h : History) :
    (summary h).receiver = .empty → (summary h).ordinary = true := by
  induction h with
  | start => exact fun _ => rfl
  | append _ e _ => cases e <;> simp [summary,add,meet] <;> grind
  | branch _ _ _ a d => simp only [summary,join,meet,Bool.and_eq_true]; split <;> grind

theorem gate (h : History) (t : Target) :
    admits (summary h) t ↔ all ordinary h ∨ all (single t) h := by
  rw [← ordinary_iff, ← receiver_iff]
  unfold admits compatible
  have := empty_ordinary h
  grind

theorem chosen {h : History} {p : Effect → Prop} (env : Nat → Bool)
    (holds : all p h) : ∀ e ∈ select env h, p e := by
  induction h with
  | start => simp [select]
  | append _ _ ih =>
    rw [all] at holds
    intro e member
    simp only [select,List.mem_append,List.mem_singleton] at member
    rcases member with old | rfl
    · exact ih holds.1 e old
    · exact holds.2
  | branch _ _ _ a d =>
    rw [all] at holds
    rw [select]
    split
    · exact a holds.1
    · exact d holds.2

theorem after_mutation {h : History} {next : Target} (env : Nat → Bool)
    (allowed : admits (summary h) next) {prior : Request}
    (seen : Effect.child prior ∈ select env h) (changed : prior.view = false) :
    ∀ ev, ∀ e ∈ select ev h, single next e := by
  rcases (gate h next).mp allowed with plain | unique
  · have bad : prior.view = true := chosen env plain _ seen
    simp [changed] at bad
  · exact fun ev => chosen ev unique

/-- Separate history equality from assumptions about the host. Equality
    includes refusals, the provisional state and any queued child effects
    provided the deterministic response function includes those results. -/
theorem replay {α : Type} (host : List Effect → Request → α)
    (xs ys : List Effect) (x y : Request) (binding : x = y)
    (same : ∀ f : Int → Effect → Int, xs.foldl f 1 = ys.foldl f 1) :
    xs = ys ∧ host xs x = host ys y := by
  have exactHistory := integer_queue xs ys same
  exact ⟨exactHistory,by rw [exactHistory,binding]⟩

/-- Even a view that changes no balances remains in the effect order.
    The statement applies to all events, including zero-value transfers. -/
theorem retained (pre post : List Effect) (e : Effect) :
    ∃ f : Int → Effect → Int,
      (pre ++ e :: post).foldl f 1 ≠ (pre ++ post).foldl f 1 := by
  apply Classical.byContradiction
  intro missing
  have same := integer_queue (pre ++ e :: post) (pre ++ post)
    (fun f => Classical.byContradiction fun ne => missing ⟨f,ne⟩)
  have len := congrArg List.length same
  simp at len

/-- The optional binding separates an import rejection from a failed
    private call. Even a binding with an empty encoding is present. -/
def refused (binding : List UInt8) (history : List Effect)
    (args : List Int) (f : Int → Effect → Int) :=
  (some binding, history.foldl f 1 :: args)

theorem distinct (binding : List UInt8) (history : List Effect)
    (args inputs : List Int) (f : Int → Effect → Int) :
    refused binding history args f ≠ (none, inputs) := by
  simp [refused]

theorem refused_iff (x y : List UInt8) (xs ys : List Effect) (a b : List Int) :
    (∀ f, refused x xs a f = refused y ys b f) ↔ x = y ∧ xs = ys ∧ a = b := by
  constructor
  · intro h
    simp only [refused, Prod.mk.injEq, Option.some.injEq, List.cons.injEq] at h
    have one := h (fun n _ => n)
    exact ⟨one.1, integer_queue xs ys (fun f => (h f).2.1), one.2.2⟩
  · rintro ⟨rfl,rfl,rfl⟩ f
    rfl

end SoraSwap.ImportHistory
