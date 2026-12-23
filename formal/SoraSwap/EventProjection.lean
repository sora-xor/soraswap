/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EventTree
import SoraSwap.KeyedQuantity
import SoraSwap.KeyedReceipt

/-! Interpret every authenticated original before dropping unrelated events.
The typed reader must distinguish unrelated events from
unsupported asset events. All quantities are bare canonical values. -/
namespace SoraSwap.EventProjection
open StateRoot (Bytes Word)
open KeyedReceipt (Cut)
open EventTree (Bound frames commit verify)
open KeyedQuantity (quantity)

inductive Effect (α : Type) where
  | created (id : Bytes) (initial : α)
  | removed (id : Bytes) (amount : α)
  | added (id : Bytes) (amount : α)
  | transferred (source destination : Bytes) (amount : α)
  | registered (id raw : Bytes)
  | total (id : Bytes) (amount : α)
  | closed (id : Bytes) (amount : α) (authority : Bytes)
  deriving DecidableEq

structure Item (α : Type) where
  domain : Option Bytes
  effect : Effect α
  deriving DecidableEq

structure Indexed where
  position : Nat
  item : Item Nat
  deriving DecidableEq

inductive Family where
  | unrelated
  | unsupported
  | asset (x : Item Bytes)

abbrev Decoder := Bytes → Family

def read : Effect Bytes → Option (Effect Nat)
  | .created id q => (quantity q).map (.created id)
  | .removed id q => (quantity q).map (.removed id)
  | .added id q => (quantity q).map (.added id)
  | .transferred a b q => (quantity q).map (.transferred a b)
  | .registered id raw => some (.registered id raw)
  | .total id q => (quantity q).map (.total id)
  | .closed id q k => (quantity q).map (fun n => .closed id n k)

def project (decode : Decoder) : Nat → List Bytes → Option (List Indexed)
  | _,[] => some []
  | i,x :: rest =>
    match decode x with
    | .unsupported => none
    | .unrelated => project decode (i+1) rest
    | .asset row => do
      let e ← read row.effect
      let tail ← project decode (i+1) rest
      return ⟨i,row.domain,e⟩ :: tail

/-- Both the native event commitment and the two state roots must belong
to the same selected execution. -/
abbrev Emitted := Cut → List Bytes → Prop

def check (decode : Decoder) (anchor : Option (Nat × Word)) (xs : List Bytes) :=
  if verify anchor xs then project decode 0 xs else none

variable {actual supplied : List Bytes}
  {rows : List Indexed} {decode : Decoder} {i : Nat}

theorem exact (safe : Bound (frames supplied) (frames actual))
    (ok : check decode (commit actual) supplied = some rows) :
    supplied = actual ∧ project decode 0 actual = some rows := by
  simp only [check] at ok
  split at ok
  · rename_i pass
    have same := EventTree.complete safe pass
    exact ⟨same,same ▸ ok⟩
  · contradiction

theorem ordered (ok : project decode i actual = some rows) :
    rows.Pairwise (fun l r => l.position < r.position) ∧
    ∀ r ∈ rows, i ≤ r.position ∧ r.position < i + actual.length := by
  induction actual generalizing i rows with
  | nil => simp [project] at ok; subst rows; simp
  | cons x xs ih =>
    rw [project] at ok
    cases h : decode x <;> rw [h] at ok
    · obtain ⟨pairs,more⟩ := ih ok
      refine ⟨pairs,?_⟩
      intro r mem
      obtain ⟨lo,hi⟩ := more r mem
      simp only [List.length_cons]
      omega
    · contradiction
    · simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
      obtain ⟨e,_,tail,pass,rfl⟩ := ok
      obtain ⟨pairs,more⟩ := ih pass
      refine ⟨List.pairwise_cons.mpr ⟨fun r mem => (more r mem).1,pairs⟩,?_⟩
      intro r mem
      rcases List.mem_cons.mp mem with rfl | later
      · simp
      · obtain ⟨lo,hi⟩ := more r later
        simp only [List.length_cons]
        omega

/-- No missing, substituted or invented asset row, even among repeated
originals. The index refers to the unfiltered event stream. -/
theorem position (ok : project decode i actual = some rows) (j : Nat) (item : Item Nat) :
    Indexed.mk (i+j) item ∈ rows ↔ ∃ raw x, actual[j]? = some raw ∧
      decode raw = .asset x ∧ item.domain = x.domain ∧ read x.effect = some item.effect := by
  induction actual generalizing i j rows with
  | nil => simp [project] at ok; subst rows; simp
  | cons x xs ih =>
    rw [project] at ok
    cases h : decode x <;> rw [h] at ok
    · cases j with
      | zero =>
        have omitted : Indexed.mk i item ∉ rows := by
          intro found
          have bad := ((ordered ok).2 _ found).1
          exact Nat.not_succ_le_self i bad
        simp [omitted,h]
      | succ j =>
        rw [show i+j.succ = i+1+j by omega]
        exact ih ok j
    · contradiction
    · simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
      obtain ⟨e,parsed,tail,pass,rfl⟩ := ok
      cases j with
      | zero =>
        have omitted : Indexed.mk i item ∉ tail := by
          intro found
          exact Nat.not_succ_le_self i (((ordered pass).2 _ found).1)
        cases item
        simp [h,parsed,omitted,eq_comm]
      | succ j =>
        rw [List.mem_cons,show i+j.succ = i+1+j by omega]
        have diff : i+1+j ≠ i := by omega
        simpa [diff] using ih pass j

theorem supported (ok : project decode i actual = some rows)
    (raw : Bytes) (seen : raw ∈ actual) :
    decode raw = .unrelated ∨ ∃ x e, decode raw = .asset x ∧ read x.effect = some e := by
  induction actual generalizing i rows with
  | nil => contradiction
  | cons x xs ih =>
    rw [project] at ok
    cases h : decode x <;> rw [h] at ok
    · rcases List.mem_cons.mp seen with rfl | later
      · exact .inl h
      · exact ih ok later
    · contradiction
    · simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
      obtain ⟨e,parsed,tail,pass,_⟩ := ok
      rcases List.mem_cons.mp seen with rfl | later
      · exact .inr ⟨_,e,h,parsed⟩
      · exact ih pass later

end SoraSwap.EventProjection
