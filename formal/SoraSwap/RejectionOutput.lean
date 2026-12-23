/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.RejectionOverlay

/-! Network rejection after dropping the attempt and settling any
governance penalties. The input ledger precedes only the fee fragment.
A healthy attempt turned into OutputLimit takes a separate path. -/
namespace SoraSwap.RejectionOutput

open RejectionSource (Source Attempt)
open RejectionBudget (Output Origin Reservation Sizes finish)
open RejectionOverlay (Controls Posting Decision decideFee Funded)
open RejectionReceipt (Receipt emitted)
open RejectionMeter (Meter Record)
open FeeLedger (Layout)
open Ledger (State Admit)

structure Terminal where
  reservation : Reservation
  origin : Origin
  sizes : Sizes
  original : String
  replacement : String
  validStructure : Bool
  witness : Bool
  pending : Bool
  prepared : Bool

def row (r : Terminal) (change : Bool) (fee : Option Receipt) :=
  if r.validStructure then
    finish r.reservation r.origin r.sizes (if change then r.replacement else r.original) fee
  else none

def applyOk (r : Terminal) := r.witness && !r.pending && r.prepared

variable {n : Nat}

structure Report (n : Nat) where
  ledger : State n
  controller : Option Record
  output : Output Receipt
  paid : Option FeeLimits.Bill

def receipt (x : Source) (p : Posting n) := emitted x p.work p.gas p.bill

def publish (x : Source) (r : Terminal) (s : State n) : Decision n → Option (Report n)
  | .abort => none
  | .discard change => (row r change none).map fun o => ⟨s,none,o,none⟩
  | .funded p => do
    let o ← row r false (receipt x p)
    if applyOk r then return ⟨p.ledger,p.controller,o,some p.bill⟩ else none

def complete (x : Source) (a : Attempt) (h : Controls) (l : Layout n) (auth : Admit n)
    (s : State n) (m : Meter) (r : Terminal) :=
  if a.reason = .outputLimit then none else publish x r s (decideFee x a h l auth s m)

def result (s : State n) (output : Option (Report n)) := (output.map Report.ledger).getD s

variable {x : Source} {a : Attempt} {h : Controls} {l : Layout n} {auth : Admit n}
    {s : State n} {m : Meter} {p : Posting n} {r : Terminal} {y : Report n}

theorem accepted {change : Bool} {fee : Option Receipt} {o : Output Receipt}
    (ok : row r change fee = some o) :
    r.validStructure ∧ r.reservation.source = r.origin ∧ r.reservation.clean ∧
    o.origin = r.origin ∧ o.receipt = fee ∧ o.count = r.reservation.count + 1 ∧
    o.bytes + r.reservation.budget.later ≤ r.reservation.budget.maxTotal := by
  unfold row at ok
  split at ok
  · obtain ⟨id,clean,source,paid,count,_,fits,_⟩ := RejectionBudget.receipt ok
    exact ⟨by assumption,id,clean,source,paid,count,fits⟩
  · contradiction

theorem discard {change : Bool} (dropped : decideFee x a h l auth s m = .discard change)
    (done : complete x a h l auth s m r = some y) :
    y.ledger = s ∧ y.controller = none ∧ y.output.receipt = none ∧ y.paid = none := by
  unfold complete at done
  split at done
  · contradiction
  rw [dropped,publish] at done
  obtain ⟨o,ok,rfl⟩ := Option.map_eq_some_iff.mp done
  exact ⟨rfl,rfl,(accepted ok).2.2.2.2.1,rfl⟩

theorem no_apply (priced : decideFee x a h l auth s m = .funded p)
    (bad : row r false (receipt x p) = none ∨ r.witness = false ∨ r.pending = true ∨
      r.prepared = false) : complete x a h l auth s m r = none := by
  simp [complete,priced,publish,applyOk]
  rcases bad with k | k | k | k <;> simp [k]

theorem fatal (bad : decideFee x a h l auth s m = .abort) :
    complete x a h l auth s m r = none := by
  simp [complete,bad,publish]

theorem closed (priced : decideFee x a h l auth s m = .funded p)
    (done : complete x a h l auth s m r = some y) :
    y.ledger = p.ledger ∧ y.controller = m.authority ∧ y.paid = some p.bill ∧
    row r false (receipt x p) = some y.output ∧ y.output.receipt = receipt x p ∧
    r.witness ∧ r.pending = false ∧ r.prepared := by
  unfold complete at done
  split at done
  · contradiction
  rw [priced,publish] at done
  obtain ⟨o,ok,t⟩ := Option.bind_eq_some_iff.mp done
  split at t
  · rename_i ready
    cases t
    exact ⟨rfl,(RejectionOverlay.exact.mp priced).authority,rfl,ok,(accepted ok).2.2.2.2.1,
      by simpa [applyOk,and_assoc] using ready⟩
  · contradiction

structure Applied (x : Source) (a : Attempt) (h : Controls) (l : Layout n) (auth : Admit n)
    (s : State n) (m : Meter) (r : Terminal) (y : Report n) (p : Posting n) : Prop where
  funded : Funded x a h l auth s m p
  after : y.ledger = p.ledger
  controller : y.controller = m.authority
  actual : y.paid = some p.bill
  reserved : row r false (receipt x p) = some y.output
  retained : y.output.receipt = receipt x p
  ownership : r.witness ∧ r.pending = false ∧ r.prepared

theorem split_result (done : complete x a h l auth s m r = some y) :
    (y.ledger = s ∧ y.controller = none ∧ y.output.receipt = none ∧ y.paid = none) ∨
    ∃ p, Applied x a h l auth s m r y p := by
  cases e : decideFee x a h l auth s m with
  | abort => rw [fatal e] at done; contradiction
  | discard c => exact .inl (discard e done)
  | funded p =>
    obtain ⟨last,ctrl,bill,ok,fee,own⟩ := closed e done
    exact .inr ⟨p,RejectionOverlay.exact.mp e,last,ctrl,bill,ok,fee,own⟩

theorem skipped (bad : a.reason ≠ .ordinary ∨ a.effectLimit = true ∨ a.signed = false ∨
    m.work = none ∨ x.exemption = .exempt ∨ m.closed = false ∨ h.deferred = true ∨
    RejectionSource.fresh x h.overlay = false) :
    result s (complete x a h l auth s m r) = s := by
  cases done : complete x a h l auth s m r with
  | none => rfl
  | some y =>
    rcases split_result done with no | ⟨p,ok⟩
    · exact no.1
    have sel := RejectionSource.chosen.mp ok.funded.selected
    have ready := ok.funded.localOk
    have bound := ok.funded.bound
    grind

end SoraSwap.RejectionOutput
