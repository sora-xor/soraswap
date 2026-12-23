/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PaymentControl
import SoraSwap.TwammControl
import SoraSwap.AmountRead
import SoraSwap.TwammPostedExamples

/-!
Compare the opening scheduler's order at a slot with the typed map read
at the start of each four-transfer fill. Later legs need no duplicate
observation, but an observed empty cell or a conflicting name fails.
-/
namespace SoraSwap.ControlOrder
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open PaymentControl (Row)
open SourceBatch (Tick)
open TwammTick.Projection (Pick)
open TwammIndexed (Manager)
open TwammControl (expand picks)

variable {n : Nat} {ρ : Resolution n} {t : Ticket} {c : Manager n} {i : Nat}
  {k : Pick} {rows : List (Row n)} {row : Row n} {x : Tick n}

structure Bound (ρ : Resolution n) (t : Ticket) (c : Manager n) (i : Nat) (k : Pick) : Prop where
  indexed : AmountRead.indexed ρ t i k.slot = some (.name (c.name k.id))
  identified : c.identify (c.name k.id) = some k.id

theorem Bound.cell (ok : Bound ρ t c i k) :
    ρ.storage.amountAt t t.address "TwammOrderBySlot" (.integer k.slot) i =
      some (some (.name (c.name k.id))) := by
  obtain ⟨_,_,id,eq,read⟩ := AmountRead.indexed_iff.mp ok.indexed
  cases eq
  exact read

def checkRow (ρ : Resolution n) (row : Row n) : Bool :=
  match row.data.tick with
  | none => true
  | some x =>
    decide (row.data.picks.length = row.size) &&
    (List.range row.size).all fun i =>
      match row.data.picks[i]? with
      | none => false
      | some k =>
        let c := x.manager
        let t := row.ticket
        decide ((i % 4 = 0 ∨
          ρ.storage.amountAt t t.address "TwammOrderBySlot" (.integer k.slot) i ≠ none) →
            AmountRead.indexed ρ t i k.slot = some (.name (c.name k.id)) ∧
            c.identify (c.name k.id) = some k.id)

def check (ρ : Resolution n) (rows : List (Row n)) : Bool := rows.all (checkRow ρ)

structure Checked (ρ : Resolution n) (rows : List (Row n)) : Prop where
  size : ∀ {row : Row n} {x}, row ∈ rows → row.data.tick = some x →
    row.data.picks.length = row.size
  first : ∀ {row : Row n} {x i k}, row ∈ rows → row.data.tick = some x →
    row.data.picks[i]? = some k → i % 4 = 0 → Bound ρ row.ticket x.manager i k
  present : ∀ {row : Row n} {x i k}, row ∈ rows → row.data.tick = some x →
    row.data.picks[i]? = some k →
    ρ.storage.amountAt row.ticket row.ticket.address "TwammOrderBySlot" (.integer k.slot) i ≠ none →
    Bound ρ row.ticket x.manager i k

theorem checked (ok : check ρ rows = true) : Checked ρ rows := by
  have each {row : Row n} {x : Tick n} (mem : row ∈ rows) (tick : row.data.tick = some x) :
      row.data.picks.length = row.size ∧
      ∀ {i : Nat} {k : Pick}, row.data.picks[i]? = some k →
        (i % 4 = 0 ∨ ρ.storage.amountAt row.ticket row.ticket.address
          "TwammOrderBySlot" (.integer k.slot) i ≠ none) → Bound ρ row.ticket x.manager i k := by
    have pass := List.all_eq_true.mp ok row mem
    simp only [checkRow,tick,Bool.and_eq_true,decide_eq_true_eq] at pass
    refine ⟨pass.1,?_⟩
    intro i k pick need
    obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp pick
    have lt : i < row.size := pass.1 ▸ bound
    have leg := List.all_eq_true.mp pass.2 i (List.mem_range.mpr lt)
    simp only [pick,decide_eq_true_eq] at leg
    exact ⟨(leg need).1,(leg need).2⟩
  exact ⟨fun mem tick => (each mem tick).1,
    fun mem tick pick start => (each mem tick).2 pick (.inl start),
    fun mem tick pick seen => (each mem tick).2 pick (.inr seen)⟩

private theorem group {ks : List Pick} {ws : List TwammOnline.Write}
    (hit : (expand ks ws)[i]? = some k) : (expand ks ws)[i - i % 4]? = some k := by
  induction ks generalizing ws i with
  | nil => simp [expand] at hit
  | cons j ks ih =>
    cases ws with
    | nil => simp [expand] at hit
    | cons w ws =>
      rw [expand] at hit ⊢
      split at hit <;> rename_i h
      · rw [ite_eq_left h]
        by_cases small : i < 4
        · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
          rcases this with rfl|rfl|rfl|rfl <;> exact hit
        rw [List.getElem?_append_right (by simp; omega)] at hit
        rw [List.getElem?_append_right (by simp; omega)]
        change (expand ks ws)[i - i % 4 - 4]? = some k
        rw [show i - i % 4 - 4 = i - 4 - (i - 4) % 4 by omega]
        exact ih hit
      · rw [ite_eq_right h]; exact ih hit

theorem anchor {s : TwammIndexed.State c} {now : Nat} {p : TwammOnline.Plan n}
    (hit : (picks s now p)[i]? = some k) : (picks s now p)[i - i % 4]? = some k :=
  group hit

/-- Every replayed leg refers back to the checked cell for the very same fill. -/
theorem Checked.anchor (ok : Checked ρ rows) {now : Nat} {p : TwammOnline.Plan n}
    (mem : row ∈ rows) (tick : row.data.tick = some x)
    (replay : row.data.picks = picks x.state now p) (hit : row.data.picks[i]? = some k) :
    Bound ρ row.ticket x.manager (i - i % 4) k := by
  rw [replay] at hit
  exact ok.first mem tick (by rw [replay]; exact ControlOrder.anchor hit) (by omega)

namespace Example
open TwammPostedExamples (tick manager funded plan policy)

def filled : Row 3 :=
  ⟨tick.approval.ticket,plan.ops.length,
    {picks := picks funded 1 plan, tick := some ⟨manager,funded⟩}⟩

def resolve (first later : Option (Option AssetValues.Value)) : Resolution 3 :=
  {policy.resolve with storage := {policy.resolve.storage with
    amountAt := fun _ a field key i =>
      if a = manager.address ∧ field = "TwammOrderBySlot" ∧ key = .integer 1 then
        if i = 0 then first else if i = 2 then later else none
      else none}}

def order := some (some (AssetValues.Value.name "order"))

theorem accepted : check (resolve order none) [filled] = true ∧
    check (resolve order order) [filled] = true :=
  ⟨rfl,rfl⟩

theorem refused : check (resolve none order) [filled] = false ∧
    check (resolve order (some none)) [filled] = false ∧
    check (resolve order (some (some (.name "other")))) [filled] = false :=
  ⟨rfl,rfl,rfl⟩

end Example
end SoraSwap.ControlOrder
