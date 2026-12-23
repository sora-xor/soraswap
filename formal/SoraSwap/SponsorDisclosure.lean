/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SponsorPrivacy

/-! Noninterference for sponsored rejection outputs. The observer
receives the ledger projection, authority record, bill, and full row.
The private program book is omitted. No condition on message length
is needed when the diagnostics themselves stay fixed. -/
namespace SoraSwap.SponsorDisclosure

open SponsorRejection (Context Decision Report finish publish decideFee before host)
open SponsorPrivacy (Agree visible)
open SponsorSettlement (Result execute)
open SponsorAudit (project)
open SponsorCapacity (Book)
open SponsorReceipt (request)

variable {n : Nat}

def observed (c : Context n) := (finish c).map project

def expose : Decision n → Option (Bool ⊕ (Ledger.State n × FeeLimits.Bill × Option RejectionReceipt.Receipt))
  | .abort => none
  | .drop change => some (.inl change)
  | .apply y => some (.inr (visible y))

def settle (replaceReason ok : Bool) : Option (Result n) → Decision n
  | none => .drop replaceReason
  | some y => if ok then .apply y else .abort

variable {c : Context n} {u : Book}

theorem congruent {x y : Option (Result n)} (eq : x.map visible = y.map visible)
    (change ok : Bool) : expose (settle change ok x) = expose (settle change ok y) := by
  cases x <;> cases y <;> simp [settle,expose] at eq ⊢
  cases ok <;> simp [eq]

def Alternative (c : Context n) (u : Book) :=
  ∀ w g b, RejectionPrice.plan c.input.source w g = .priced b →
    RejectionSource.take c.input.source.exemption c.input.attempt (some c.input.meter) =
      .settle w → RejectionSource.checkedGas w c.input.meter = some g →
    Agree c.terms (request c.input.source c.choice) c.book u (FeeLimits.charges b)

theorem decisions (eq : Alternative c u) :
    expose (decideFee c) = expose (decideFee {c with book := u}) := by
  simp only [decideFee,host,before]
  split
  · rfl
  split <;> try rfl
  rename_i w work
  split
  · rfl
  split
  · rfl
  rename_i g gas
  split <;> try rfl
  rename_i bill plan
  let other := {c with book := u}
  have same := SponsorPrivacy.receipt (h := host c)
    (src := c.input.source) (sel := c.choice) (prep := c.input.controls.preparation)
    (meter := RejectionPrice.meter c.input.source w g) (a := before c) (z := before other)
    (eq w g bill plan work gas) rfl
  have h := congruent same (c.input.source.exemption != .successOnly)
    ((c.input.meter.authority.isNone || c.input.controls.controllerOk) &&
      RejectionOverlay.intact c.input.source c.input.controls)
  cases a : execute (host c) c.input.source c.choice (before c)
      c.input.controls.preparation (RejectionPrice.meter c.input.source w g) bill <;>
    cases b : execute (host c) c.input.source c.choice (before other)
      c.input.controls.preparation (RejectionPrice.meter c.input.source w g) bill <;>
    rw [a,b] at h <;> simp only [host,before,other] at a b <;> simp only [a,b] <;> exact h

theorem projected {x y : Decision n} (same : expose x = expose y) :
    (publish c x).map project = (publish {c with book := u} y).map project := by
  cases x <;> cases y <;> simp [expose,visible] at same
  · rfl
  · subst_vars
    simp only [publish,Option.map_map]
    rfl
  · obtain ⟨ledger,bill,fee⟩ := same
    simp only [publish,fee]
    rename_i left right
    cases RejectionOutput.row c.input.terminal false right.receipt <;>
      simp [project,ledger,bill] <;> split <;> simp [project,ledger]

theorem indistinguishable (eq : Alternative c u) :
    observed c = observed {c with book := u} := by
  exact projected (decisions eq)

end SoraSwap.SponsorDisclosure
