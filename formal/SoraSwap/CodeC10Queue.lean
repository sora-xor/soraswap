/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Ledger

/-!
The host searches the asset definition prefix backwards before a
transfer. A removal is a hit that suppresses fallback. A nested
rollback can leave a conservative upper bound on the last definition
change, so the invariant only constrains the skipped suffix.
-/
namespace SoraSwap.CodeC10Queue
open Ledger (Asset)

inductive Policy where
  | global
  | restricted
  deriving DecidableEq, Repr

inductive Scope where
  | global
  | dataspace (id : Nat)
  deriving DecidableEq, Repr

def scope : Policy → Option Nat → Option Scope
  | .global,_ => some .global
  | .restricted,some d => some (.dataspace d)
  | .restricted,none => none

abbrev Catalog := Asset → Option Policy

/-- None means unrelated. A change with policy none removes a definition. -/
abbrev Change (α : Type) := α → Option (Asset × Option Policy)

structure Queue (α : Type) where
  items : List α
  mark : Nat

variable {α : Type}

def Valid (change : Change α) (q : Queue α) :=
  q.mark ≤ q.items.length ∧ ∀ e ∈ q.items.drop q.mark, change e = none

def empty : Queue α := ⟨[],0⟩

def push (change : Change α) (q : Queue α) (e : α) : Queue α :=
  ⟨q.items ++ [e], if (change e).isSome then q.items.length + 1 else q.mark⟩

def rollback (q : Queue α) (len : Nat) : Queue α :=
  ⟨q.items.take len,min q.mark len⟩

def splice (q staged : Queue α) : Queue α :=
  ⟨q.items ++ staged.items,if staged.mark = 0 then q.mark else q.items.length + staged.mark⟩

def changeAt (change : Change α) (a : Asset) (e : α) : Option (Option Policy) :=
  (change e).bind fun (id,policy) => if id = a then some policy else none

def applyOne (change : Change α) (s : Catalog) (e : α) : Catalog :=
  fun a => (changeAt change a e).getD (s a)

def replay (change : Change α) (s : Catalog) (es : List α) : Catalog :=
  es.foldl (applyOne change) s

def lookup (change : Change α) (s : Catalog) (q : Queue α) (a : Asset) : Option Policy :=
  ((q.items.take q.mark).reverse.findSome? (changeAt change a)).getD (s a)

variable {q staged : Queue α} {change : Change α} {s : Catalog} {a : Asset}

theorem initial (change : Change α) : Valid change empty := by simp [Valid,empty]

theorem pushed (h : Valid change q) (e : α) : Valid change (push change q e) := by
  cases eq : change e with
  | some d => simp [Valid,push,eq]
  | none =>
    simp only [push,eq,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Valid,
      List.length_append,List.length_singleton,List.drop_append_of_le_length h.1]
    refine ⟨by have := h.1; omega,fun y mem => ?_⟩
    rcases List.mem_append.mp mem with old|last
    · exact h.2 _ old
    · exact List.mem_singleton.mp last ▸ eq

theorem spliced (left : Valid change q) (right : Valid change staged) :
    Valid change (splice q staged) := by
  simp only [splice,Valid,List.length_append]
  split
  · rename_i zero
    rw [List.drop_append_of_le_length left.1]
    refine ⟨Nat.le_trans left.1 (Nat.le_add_right _ _),fun e mem => ?_⟩
    rcases List.mem_append.mp mem with old|later
    · exact left.2 e old
    · exact right.2 e (by simpa [zero] using later)
  · rw [List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append,Nat.add_sub_cancel_left]
    exact ⟨Nat.add_le_add_left right.1 _,right.2⟩

theorem rolled (h : Valid change q) (len : Nat) : Valid change (rollback q len) := by
  simp only [rollback,Valid,List.length_take]
  refine ⟨by have := h.1; omega,?_⟩
  by_cases bound : q.mark ≤ len
  · rw [Nat.min_eq_left bound,List.drop_take]
    exact fun e mem => h.2 e (List.mem_of_mem_take mem)
  · rw [Nat.min_eq_right (by omega)]
    simp

theorem reversed (es : List α) :
    (es.reverse.findSome? (changeAt change a)).getD (s a) = replay change s es a := by
  induction es generalizing s with
  | nil => rfl
  | cons e rest ih =>
    rw [List.reverse_cons,List.findSome?_append]
    change _ = replay change (applyOne change s e) rest a
    rw [← ih]
    cases rest.reverse.findSome? (changeAt change a) <;> simp [applyOne]

theorem ignored {es : List α} (clean : ∀ e ∈ es, change e = none) :
    replay change s es = s := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    have idle : applyOne change s e = s := by
      funext x
      simp [applyOne,changeAt,clean e List.mem_cons_self]
    change replay change (applyOne change s e) rest = s
    rw [idle]
    exact ih (fun x h => clean x (List.mem_cons_of_mem _ h))

theorem concat (s : Catalog) (change : Change α) (xs ys : List α) :
    replay change s (xs ++ ys) = replay change (replay change s xs) ys :=
  List.foldl_append

theorem resolves (h : Valid change q) :
    lookup change s q = replay change s q.items := by
  funext x
  rw [lookup,reversed]
  have eq := concat s change (q.items.take q.mark) (q.items.drop q.mark)
  rw [List.take_append_drop,ignored h.2] at eq
  exact congrFun eq.symm x

theorem afterPush (h : Valid change q) (e : α) :
    lookup change s (push change q e) = applyOne change (lookup change s q) e := by
  rw [resolves (pushed h _),resolves h]
  exact concat s change q.items [e]

theorem afterSplice (left : Valid change q) (right : Valid change staged) :
    lookup change s (splice q staged) = lookup change (lookup change s q) staged := by
  rw [resolves (spliced left right),resolves left,resolves right]
  exact concat s change q.items staged.items

/-- The rollback marker need not return to its old value. The effect
list and every subsequent lookup do return to their old values. -/
theorem restored {later : Queue α} (start : Valid change q)
    (finish : Valid change later) (pre : List.IsPrefix q.items later.items) :
    let back := rollback later q.items.length
    back.items = q.items ∧ Valid change back ∧ lookup change s back = lookup change s q := by
  have eq : (rollback later q.items.length).items = q.items := by
    obtain ⟨rest,hit⟩ := pre
    simp only [rollback,← hit,List.take_left]
  exact ⟨eq,rolled finish _,by rw [resolves (rolled finish _),resolves start,eq]⟩

theorem latest {e : α} {id : Asset} {p : Option Policy}
    (valid : Valid change q) (changed : change e = some (id,p)) :
    lookup change s (push change q e) a = if id = a then p else lookup change s q a := by
  rw [afterPush valid]
  by_cases eq : id = a <;> simp [applyOne,changeAt,changed,eq]

theorem unchanged {e : α} (valid : Valid change q) (idle : change e = none) :
    lookup change s (push change q e) = lookup change s q := by
  rw [afterPush valid]
  funext x
  simp [applyOne,changeAt,idle]

def transfer (change : Change α) (query : Option Catalog) (q : Queue α) (id : Asset)
    (dataspace : Option Nat) : Option Scope := do
  let state ← query
  let policy ← lookup change state q id
  scope policy dataspace

theorem globalOnly {query : Option Catalog} (valid : Valid change q) {result : Scope} :
    transfer change query q a none = some result ↔
      result = .global ∧ ∃ state, query = some state ∧ replay change state q.items a = some .global := by
  cases query with
  | none => simp [transfer]
  | some state =>
    simp only [transfer,Option.bind_eq_bind,Option.bind_some,resolves valid]
    simp only [Option.some.injEq,exists_eq_left']
    cases replay change state q.items a with
    | none => simp
    | some policy => cases policy <;> simp [scope,eq_comm]

theorem restricted {d : Nat} (valid : Valid change q) :
    transfer change (some s) q a (some d) = some (.dataspace d) ↔
      replay change s q.items a = some .restricted := by
  simp only [transfer,Option.bind_eq_bind,Option.bind_some,resolves valid]
  cases replay change s q.items a with
  | none => simp
  | some policy => cases policy <;> simp [scope]

end SoraSwap.CodeC10Queue
