/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10PriceSchedule
import SoraSwap.CodeC10PrincipalBatch

/-! Debit the SCALL instruction, reserve the quote, then settle the
host result. Only the completed case can advance a receipt. The price
on a failed host call is an explicit input, if the host supplied one. -/
namespace SoraSwap.CodeC10PriceDebit
open CodeC10ReturnGas (maximum)
open CodeC10PriceSchedule (Price Exact check)
open CodeC10PrincipalValue (Context)
open CodeC10PrincipalFrame (issue fields inputs)
open CodeC10PrincipalTree (Visit)
open CodeC10PrincipalBatch (Policy frame)
open CodeC10DeliveryPacket (state states)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestHistory (Occurrence)
open CodeC10GuestIsolation (Same)
open CodeC10HostQueue (issued)
open CodeC10PriceSchedule (meter)

def scall := 5

inductive Outcome where
  | success (actual : Nat)
  | rejected (measured : Option Nat)
  deriving DecidableEq, Repr

inductive Result where
  | shortOpcode (left : Nat)
  | shortQuote (left : Nat)
  | exceeded
  | stopped (left : Nat)
  | paid (left : Nat)
  deriving DecidableEq, Repr

abbrev cost (reserve : Nat) (out : Outcome) :=
  match out with
  | .success n => n
  | .rejected measured => measured.getD reserve

def debit (limit before reserve : Nat) (out : Outcome) : Result :=
  if before < scall then .shortOpcode before
  else
    let available := before - scall
    if available < reserve then .shortQuote available
    else
      let used := cost reserve out
      if reserve < used then .exceeded
      else
        let left := min limit (min maximum (available - reserve + (reserve - used)))
        match out with
        | .success _ => .paid left
        | .rejected _ => .stopped left

structure Reading where
  policy : Policy
  before : Nat

structure Payment where
  before : Nat
  price : Price
  deriving DecidableEq, Repr

def Payment.spent (p : Payment) := scall + p.price.actual
def Payment.next (p : Payment) := p.before - p.spent

def Fits (limit previous : Nat) (p : Payment) :=
  previous ≤ limit ∧ limit ≤ maximum ∧ p.before ≤ previous ∧
    scall + p.price.quoted ≤ p.before ∧ p.price.actual ≤ p.price.quoted

instance (limit previous : Nat) (p : Payment) : Decidable (Fits limit previous p) := by
  unfold Fits; infer_instance

variable {limit previous before reserve used left : Nat} {p : Payment}

theorem success (cap : limit ≤ maximum) (bound : before ≤ limit) :
    debit limit before reserve (.success used) = .paid left ↔
      scall + reserve ≤ before ∧ used ≤ reserve ∧ left + scall + used = before := by
  simp only [debit,cost]
  split
  · exact ⟨fun h => by contradiction,fun h => by omega⟩
  split
  · exact ⟨fun h => by contradiction,fun h => by omega⟩
  by_cases h : reserve < used
  · rw [ite_eq_left h]
    exact ⟨fun hh => by contradiction,fun hh => by omega⟩
  rw [ite_eq_right h,Result.paid.injEq]
  omega

theorem charged (ok : Fits limit previous p) :
    debit limit p.before p.price.quoted (.success p.price.actual) = .paid p.next ∧
    p.next + p.spent = p.before ∧ p.next ≤ previous := by
  unfold Fits at ok
  unfold Payment.next Payment.spent
  rw [success ok.2.1 (by omega)]
  omega

theorem failed (cap : limit ≤ maximum) (bound : before ≤ limit)
    (enough : scall + reserve ≤ before) :
    debit limit before reserve (.rejected none) = .stopped (before - scall - reserve) := by
  simp only [debit,cost,Option.getD_none,ite_eq_right (show ¬ before < scall by omega),
    ite_eq_right (show ¬ before - scall < reserve by omega),Nat.lt_irrefl,↓reduceIte]
  congr 1
  omega

theorem exceeded (enough : scall + reserve ≤ before) (over : reserve < used) :
    debit limit before reserve (.success used) = .exceeded := by
  simp only [debit,cost,ite_eq_right (show ¬ before < scall by omega),
    ite_eq_right (show ¬ before - scall < reserve by omega)]
  rw [ite_eq_left over]

theorem short (opcode : scall ≤ before) (insufficient : before < scall + reserve) (out : Outcome) :
    debit limit before reserve out = .shortQuote (before - scall) := by
  rw [debit,ite_eq_right (Nat.not_lt.mpr opcode)]
  exact ite_eq_left (by omega)

variable {n : Nat} {c : Context n} {a : Visit} {m : Reading} {j k : Invocation}
    {v : Occurrence}

def evaluate (c : Context n) (a : Visit) (m : Reading) := do
  let s ← state a.guest a.event.cut
  let price ← check c (frame a m.policy s) a.window
  return Payment.mk m.before price

def At (c : Context n) (a : Visit) (m : Reading) (p : Payment) :=
  p.before = m.before ∧ ∃ s r, state a.guest a.event.cut = some s ∧
    let f := frame a m.policy s
    issue c f a.window = some r ∧ inputs f a.window ∧ fields c f a.window r ∧
    meter (issued r.op (r.home.getD "")) = some p.price.actual ∧ Exact f a.window p.price

theorem evaluated (ok : evaluate c a m = some p) : At c a m p := by
  simp only [evaluate,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨s,ran,price,seen,rfl⟩ := ok
  obtain ⟨r,got⟩ := CodeC10PriceSchedule.accepted seen
  exact ⟨rfl,s,r,ran,got⟩

theorem parallel (same : Same j k) :
    evaluate c ⟨j,v⟩ m = evaluate c ⟨k,v⟩ m := by
  have eq (s t : CodeC10Guest.State) (h : CodeC10GuestPrivacy.Same s t) :
      check c (frame ⟨j,v⟩ m.policy s) (Visit.window ⟨j,v⟩) =
      check c (frame ⟨k,v⟩ m.policy t) (Visit.window ⟨k,v⟩) := by
    cases same
    exact CodeC10PriceSchedule.stale (u := t.space) h.space
  simp only [evaluate,bind,pure]
  cases x : state j v.cut with
  | none =>
    cases y : state k v.cut with
    | none => simp
    | some s =>
      obtain ⟨_,found,_⟩ := states same.symm _ _ y
      rw [x] at found
      contradiction
  | some s =>
    obtain ⟨t,y,rel⟩ := states same _ _ x
    simp only [y,Option.bind_some,eq s t rel]

end SoraSwap.CodeC10PriceDebit
