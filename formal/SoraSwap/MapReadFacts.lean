/- SPDX-License-Identifier: Apache-2.0 -/
import Std

/-!
Semantic conditions for two map-read simplifications in quantified specifications.
A column models one numeric leaf (including an integer coefficient at fixed scale).
The key type can represent an entire binder tuple. The domain and stored-value
predicate are parameters so the proof does not assume every integer is well typed.
These results concern the formulas below. They leave the Rust implementation,
choice of binder, and generation of the type predicates outside the proof.
-/
namespace SoraSwap.MapReadFacts

structure Column (κ : Type) where
  code : κ → Int
  leaf : κ → Int

variable {κ : Type} {k : κ} {s t u : Column κ}
  {D F B : κ → Prop} {V : Int → Prop}

def get (m : Column κ) (i : κ) : Option Int :=
  if m.code i = 1 then some (m.leaf i) else none

/-- Per-key presence, absent-leaf and present-payload facts of a numeric read. -/
def Valid (V : Int → Prop) (m : Column κ) (i : κ) : Prop :=
  (m.code i = 0 ∨ m.code i = 1) ∧
  (m.code i = 1 ∨ m.leaf i = 0) ∧
  (m.code i = 1 → V (m.leaf i))

def Admitted (D : κ → Prop) (V : Int → Prop) (m : Column κ) : Prop :=
  ∀ i, D i → Valid V m i

theorem getD_eq_leaf_iff (h : Valid V s k) (fallback : Int) :
    (get s k).getD fallback = s.leaf k ↔ s.code k = 1 ∨ fallback = 0 := by
  by_cases present : s.code k = 1
  · simp [get, present]
  · simp [get, present, h.2.1.resolve_left present]

theorem getD_zero (h : Admitted D V s) (key : D k) :
    (get s k).getD 0 = s.leaf k := by
  exact (getD_eq_leaf_iff (h k key) 0).mpr (.inr rfl)

theorem getD_nonzero (h : Admitted D V s) (key : D k) {fallback : Int}
    (nonzero : fallback ≠ 0) :
    (get s k).getD fallback = s.leaf k ↔ s.code k = 1 := by
  simp [getD_eq_leaf_iff (h k key), nonzero]

/-- A universal with local read facts as guards, as used when proving goals. -/
def Guarded (D F B : κ → Prop) : Prop := ∀ i, D i ∧ F i → B i

/-- The positive outer universal assumption retains its typed domain. -/
def Lifted (D F B : κ → Prop) : Prop := ∀ i, D i → F i ∧ B i

theorem lifted_iff : Lifted D F B ↔ (∀ i, D i → F i) ∧ Guarded D F B := by
  constructor
  · exact fun h => ⟨fun i d => (h i d).1, fun i p => (h i p.1).2⟩
  · exact fun ⟨f,g⟩ i d => ⟨f i d, g i ⟨d,f i d⟩⟩

theorem guarded_iff_lifted (valid : ∀ i, D i → F i) :
    Guarded D F B ↔ Lifted D F B := by
  rw [lifted_iff, and_iff_right valid]

structure Credit (κ : Type) where
  receiver : κ
  amount : Nat

variable [DecidableEq κ] {a b : Credit κ} {cs : List (Credit κ)}

def Credit.delta (c : Credit κ) (i : κ) : Int :=
  if i = c.receiver then c.amount else 0

def ReadFacts (V : Int → Prop) (s t : Column κ) (i : κ) : Prop :=
  Valid V s i ∧ Valid V t i

def Change (s t : Column κ) (c : Credit κ) (i : κ) : Prop :=
  (get t i).getD 0 = (get s i).getD 0 + c.delta i

def Post (D : κ → Prop) (V : Int → Prop) (s t : Column κ) (c : Credit κ) : Prop :=
  Lifted D (ReadFacts V s t) (Change s t c)

/-- Direct selection skips the read facts for these two literal-zero reads. -/
def Raw (D : κ → Prop) (s t : Column κ) (c : Credit κ) : Prop :=
  ∀ i, D i → t.leaf i = s.leaf i + c.delta i

theorem post_iff : Post D V s t a ↔ Admitted D V s ∧ Admitted D V t ∧ Raw D s t a := by
  constructor
  · intro h
    have hs : Admitted D V s := fun i d => (h i d).1.1
    have ht : Admitted D V t := fun i d => (h i d).1.2
    refine ⟨hs, ht, fun i d => ?_⟩
    rw [← getD_zero ht d, ← getD_zero hs d]
    exact (h i d).2
  · rintro ⟨hs, ht, raw⟩ i d
    refine ⟨⟨hs i d,ht i d⟩, ?_⟩
    unfold Change
    rw [getD_zero ht d, getD_zero hs d]
    exact raw i d

theorem guarded_iff_raw (hs : Admitted D V s) (ht : Admitted D V t) :
    Guarded D (ReadFacts V s t) (Change s t a) ↔ Raw D s t a := by
  rw [guarded_iff_lifted (F := ReadFacts V s t) (fun i d => ⟨hs i d, ht i d⟩)]
  exact post_iff.trans ((and_iff_right hs).trans (and_iff_right ht))

/-- A concrete store makes the credited key present and leaves every other cell intact. -/
def credit (s : Column κ) (c : Credit κ) : Column κ where
  code i := if i = c.receiver then 1 else s.code i
  leaf i := if i = c.receiver then (get s i).getD 0 + c.amount else s.leaf i

theorem credit_post (hs : Admitted D V s) (key : D a.receiver)
    (fits : V ((get s a.receiver).getD 0 + a.amount)) : Post D V s (credit s a) a := by
  refine post_iff.mpr ⟨hs, ?_, ?_⟩
  · intro i d
    by_cases hit : i = a.receiver
    · subst i
      simp [Valid, credit, fits]
    · simpa [Valid, credit, hit] using hs i d
  · intro i d
    by_cases hit : i = a.receiver
    · subst i
      simp [credit, Credit.delta, getD_zero hs key]
    · simp [credit, Credit.delta, hit]

theorem two_credits (first : Post D V s t a) (second : Post D V t u b) (key : D k) :
    Valid V t k ∧ (get u k).getD 0 = (get s k).getD 0 + a.delta k + b.delta k := by
  refine ⟨(first k key).1.2, ?_⟩
  rw [show (get u k).getD 0 = _ from (second k key).2,
      show (get t k).getD 0 = _ from (first k key).2]

/-- Direct selection omits the local read facts. Its equations can still compose
    through shared intermediate columns using only endpoint admission for reads. -/
inductive RawHistory (D : κ → Prop) :
    Column κ → List (Credit κ) → Column κ → Prop
  | nil {s : Column κ} : RawHistory D s [] s
  | cons {s t u : Column κ} {a : Credit κ} {cs : List (Credit κ)} :
      Raw D s t a → RawHistory D t cs u → RawHistory D s (a :: cs) u

theorem RawHistory.total (h : RawHistory D s cs u) (key : D k) :
    u.leaf k = s.leaf k + (cs.map fun c => c.delta k).sum := by
  induction h with
  | nil => simp
  | cons step _ ih =>
    rw [ih, step k key, List.map_cons, List.sum_cons, Int.add_assoc]

theorem RawHistory.read (h : RawHistory D s cs u) (hs : Admitted D V s)
    (hu : Admitted D V u) (key : D k) :
    (get u k).getD 0 = (get s k).getD 0 + (cs.map fun c => c.delta k).sum := by
  rw [getD_zero hs key, getD_zero hu key, h.total key]

/-- Consecutive assumptions refer to the same intermediate column. -/
inductive History (D : κ → Prop) (V : Int → Prop) :
    Column κ → List (Credit κ) → Column κ → Prop
  | nil {s : Column κ} : Admitted D V s → History D V s [] s
  | cons {s t u : Column κ} {a : Credit κ} {cs : List (Credit κ)} :
      Post D V s t a → History D V t cs u → History D V s (a :: cs) u

theorem History.raw (h : History D V s cs u) :
    Admitted D V s ∧ Admitted D V u ∧ RawHistory D s cs u := by
  induction h with
  | nil hs => exact ⟨hs, hs, .nil⟩
  | cons step _ ih =>
    obtain ⟨hs, _, raw⟩ := post_iff.mp step
    exact ⟨hs, ih.2.1, .cons raw ih.2.2⟩

theorem History.read (h : History D V s cs u) (key : D k) :
    (get u k).getD 0 = (get s k).getD 0 + (cs.map fun c => c.delta k).sum := by
  obtain ⟨hs, hu, raw⟩ := h.raw
  exact raw.read hs hu key

end SoraSwap.MapReadFacts
