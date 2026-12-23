/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StateHistory
import SoraSwap.StateIndex

/-! Back the non-indexed principal lookups with authenticated physical
    cells. A single resolver stands for every use in a series, so its
    value must hold at every prefix through the last payment. -/
namespace SoraSwap.StateCatalog
open StateRoot (Bytes)
open StatePoint (Proof Store)
open StateJournal (Event Image apply)
open StateCell (Codec)
open AssetValues (Value)
open AssetInstruction (Resolution)

abbrev Registry := String → Option String

def keeps (k : Bytes) (v : Option Bytes) (e : Event) :=
  match e.write with
  | none => true
  | some (x,y) => decide (k ≠ x ∨ v = y)

def stable (k : Bytes) (v : Option Bytes) : List Event → Bool
  | [] => true
  | e :: es => if keeps k v e then stable k v es else decide (Event.payment ∉ es)

def Through (s : Image) (k : Bytes) (v : Option Bytes) (es : List Event) :=
  ∀ l r, es = l ++ r → Event.payment ∈ r → l.foldl apply s k = v

variable {s : Image} {k : Bytes} {v : Option Bytes} {e : Event} {es : List Event}
  {c : Codec} {owners : Registry} {ps : List Proof} {db : Store}
  {addr name : String} {key : Option Value} {x : Option Value} {n : Nat} {ρ : Resolution n}

theorem keeps_iff (start : s k = v) : keeps k v e = true ↔ apply s e k = v := by
  unfold keeps apply
  cases e.write with
  | none => simp [start]
  | some pair =>
    obtain ⟨a,b⟩ := pair
    by_cases h : k = a
    · simp [StateJournal.update,h,eq_comm]
    · simp [StateJournal.update,h,start]

theorem stable_iff (start : s k = v) : stable k v es = true ↔ Through s k v es := by
  induction es generalizing s with
  | nil => simp [stable,Through]
  | cons e es ih =>
    rw [stable]
    split
    · rename_i ok
      rw [ih ((keeps_iff start).mp ok)]
      constructor
      · intro yes l r cut paid
        cases l with
        | nil => exact start
        | cons a more =>
          obtain ⟨rfl,tail⟩ := List.cons.inj cut
          exact yes _ _ tail paid
      · intro yes l r cut paid
        exact yes (e :: l) r (by simp [cut]) paid
    · rename_i no
      rw [decide_eq_true_eq]
      constructor
      · intro last l r cut paid
        cases l with
        | nil => exact start
        | cons a more =>
          have h := (List.cons.inj cut).2
          exact False.elim (last (h.symm ▸ List.mem_append_right _ paid))
      · intro yes paid
        exact no ((keeps_iff start).mpr (yes [e] es rfl paid))

def read (c : Codec) (owners : Registry) (ps : List Proof) (es : List Event)
    (addr name : String) (key : Option Value) : Option (Option Value) := do
  let owner ← owners addr
  let slot ← StateCell.select owner name key
  let path ← StateCell.path c addr slot.field.name key
  let raw ← StateJournal.opening ps path
  if stable path raw es then StateCell.decode c slot raw else none

def Source (c : Codec) (owners : Registry) (s : Image) (es : List Event)
    (addr name : String) (key x : Option Value) : Prop :=
  ∃ owner slot path raw, owners addr = some owner ∧ StateCell.select owner name key = some slot ∧
    StateCell.path c addr slot.field.name key = some path ∧ s path = raw ∧
    Through s path raw es ∧ StateCell.decode c slot raw = some x ∧ (x = none ↔ raw = none)

theorem source (opened : StateJournal.Extends (StateJournal.opening ps) s)
    (hit : read c owners ps es addr name key = some x) :
    Source c owners s es addr name key x := by
  simp only [read,bind,Option.bind_eq_some_iff] at hit
  obtain ⟨owner,one,slot,two,path,three,raw,four,decoded⟩ := hit
  split at decoded
  · rename_i safe
    have initial := opened _ _ four
    refine ⟨owner,slot,path,raw,one,two,three,initial,(stable_iff initial).mp safe,decoded,?_⟩
    rw [← StateCell.missing (c := c) (s := slot),decoded,Option.some.injEq]
  · contradiction

def account (ρ : Resolution n) : Option (Option Value) → Option (Fin n)
  | some (some (.account a)) => ρ.account a
  | _ => none

def asset (ρ : Resolution n) : Option (Option Value) → Option Ledger.Asset
  | some (some (.asset a)) => ρ.asset a
  | _ => none

def resolve (c : Codec) (owners : Registry) (ps : List Proof) (es : List Event)
    (ρ : Resolution n) : Resolution n :=
  { ρ with storage := { ρ.storage with
      accountAt := fun addr name => account ρ (read c owners ps es addr name none)
      assetAt := fun addr name => asset ρ (read c owners ps es addr name none)
      mapAt := fun addr name k => read c owners ps es addr name (some k) } }

structure Bound (c : Codec) (owners : Registry) (s : Image) (es : List Event) (ρ : Resolution n) :
    Prop where
  accounts : ∀ addr name id, ρ.storage.accountAt addr name = some id →
    ∃ a, ρ.account a = some id ∧ Source c owners s es addr name none (some (.account a))
  assets : ∀ addr name id, ρ.storage.assetAt addr name = some id →
    ∃ a, ρ.asset a = some id ∧ Source c owners s es addr name none (some (.asset a))
  mapped : ∀ addr name k v, ρ.storage.mapAt addr name k = some v →
    Source c owners s es addr name (some k) v

theorem bound (opened : StateJournal.Extends (StateJournal.opening ps) s) :
    Bound c owners s es (resolve c owners ps es ρ) := by
  constructor
  · intro addr name id hit
    change account ρ (read c owners ps es addr name none) = some id at hit
    unfold account at hit
    split at hit
    · rename_i a eq
      exact ⟨a,hit,source opened eq⟩
    · contradiction
  · intro addr name id hit
    change asset ρ (read c owners ps es addr name none) = some id at hit
    unfold asset at hit
    split at hit
    · rename_i a eq
      exact ⟨a,hit,source opened eq⟩
    · contradiction
  · exact fun _ _ _ _ hit => source opened hit

theorem preserved {controls : StateReading.Controls} {fs : List StateReading.Frame}
    (ok : Bound c owners s es ρ) :
    Bound c owners s es (StateReading.resolve c controls fs ρ) :=
  ⟨ok.accounts,ok.assets,ok.mapped⟩

theorem movement : stable [1] (some [7]) [.set [1] [8],.set [1] [7],.payment] = false ∧
    stable [1] (some [7]) [.payment,.delete [1]] = true ∧
    stable [1] none [.set [1] [],.payment] = false ∧
    stable [1] (some [7]) [.set [2] [9],.set [1] [7],.payment] = true := by
  decide +kernel

end SoraSwap.StateCatalog
