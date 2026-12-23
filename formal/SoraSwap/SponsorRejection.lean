/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SponsorSettlement
import SoraSwap.RejectionDelivery

/-! Sponsored fee attempt after a signed business rejection. Entry
balances and budget counters follow rollback and any penalty work.
A deferred attempt never supplies a terminal fee result. -/
namespace SoraSwap.SponsorRejection

open RejectionDelivery (Observation)
open RejectionSource (take checkedGas fresh)
open RejectionOverlay (intact)
open RejectionOutput (row applyOk)
open SponsorSettlement (Result Completed execute)
open SponsorPayment (Host Store)
open SponsorReceipt (Selection selected)
open RejectionMeter (Work Record)
open SponsorCapacity (Book Terms)
open RejectionReceipt (Receipt)
open SigningFiles (Bytes)

variable {n : Nat}

structure Context (n : Nat) where
  input : Observation n
  choice : Selection
  book : Book
  custody : Bytes
  terms : Terms
  decisions : SponsorFlows.Decisions

def host (c : Context n) : Host n :=
  ⟨c.input.layout,c.custody,c.input.auth,c.decisions,c.terms⟩

def before (c : Context n) : Store n := ⟨c.book,c.input.initial⟩

inductive Decision (n : Nat) where
  | abort
  | drop (change : Bool)
  | apply (y : Result n)

def decideFee (c : Context n) : Decision n :=
  let z := c.input
  let x := z.source
  let h := z.controls
  if z.attempt.reason = .outputLimit ∨ selected x c.choice = false then .abort else
  match take x.exemption z.attempt (some z.meter) with
  | .abort => .abort
  | .skip => .drop false
  | .settle w =>
    if !fresh x h.overlay || h.deferred || h.quotaRejected then .abort else
    match checkedGas w z.meter with
    | none => .abort
    | some g =>
      match RejectionPrice.plan x w g with
      | .invalid => .drop true
      | .free => .drop false
      | .priced b =>
        let m := RejectionPrice.meter x w g
        match execute (host c) x c.choice (before c) h.preparation m b with
        | none => .drop (x.exemption != .successOnly)
        | some y =>
          if (z.meter.authority.isNone || h.controllerOk) && intact x h then .apply y
          else .abort

structure Report (n : Nat) where
  store : Store n
  controller : Option Record
  output : RejectionBudget.Output Receipt
  bill : Option FeeLimits.Bill

def publish (c : Context n) : Decision n → Option (Report n)
  | .abort => none
  | .drop change => (row c.input.terminal change none).map fun o => ⟨before c,none,o,none⟩
  | .apply y => do
    let o ← row c.input.terminal false y.receipt
    if applyOk c.input.terminal then
      return ⟨y.store,c.input.meter.authority,o,some y.bill⟩
    else none

def finish (c : Context n) := publish c (decideFee c)

structure Applied (c : Context n) (y : Result n) (w : Work) (g : Nat) : Prop where
  selectedWork : take c.input.source.exemption c.input.attempt (some c.input.meter) = .settle w
  source : fresh c.input.source c.input.controls.overlay
  localOk : c.input.controls.deferred = false
  quota : c.input.controls.quotaRejected = false
  gas : checkedGas w c.input.meter = some g
  price : RejectionPrice.plan c.input.source w g = .priced y.bill
  completion : Completed (host c) c.input.source c.choice (before c) c.input.controls.preparation
    (RejectionPrice.meter c.input.source w g) y
  controller : c.input.meter.authority.isNone ∨ c.input.controls.controllerOk
  clean : intact c.input.source c.input.controls

variable {c : Context n} {y : Result n} {v : Report n}

theorem debited (ok : decideFee c = .apply y) : ∃ w g, Applied c y w g := by
  unfold decideFee at ok
  dsimp only at ok
  split at ok
  · contradiction
  split at ok <;> try contradiction
  rename_i w work
  split at ok
  · contradiction
  rename_i start
  simp at start
  split at ok
  · contradiction
  rename_i g gas
  split at ok <;> try contradiction
  rename_i b price
  split at ok
  · contradiction
  rename_i res charged
  split at ok
  · rename_i pass
    cases ok
    obtain ⟨eq,paid⟩ := SponsorSettlement.exact charged (fun _ => (RejectionPrice.priced.mp price).1)
    simp only [Bool.and_eq_true,Bool.or_eq_true] at pass
    exact ⟨w,g,work,start.1.1,start.1.2,start.2,gas,eq.symm ▸ price,paid,pass.1,pass.2⟩
  · contradiction

theorem no_apply (priced : decideFee c = .apply y)
    (bad : row c.input.terminal false y.receipt = none ∨ c.input.terminal.witness = false ∨
      c.input.terminal.pending = true ∨ c.input.terminal.prepared = false) : finish c = none := by
  simp [finish,priced,publish,applyOk]
  rcases bad with k | k | k | k <;> simp [k]

theorem split_result (done : finish c = some v) :
    (v.store = before c ∧ v.controller = none ∧ v.output.receipt = none ∧ v.bill = none) ∨
    ∃ y w g, Applied c y w g ∧ v.store = y.store ∧ v.controller = c.input.meter.authority ∧
      v.output.receipt = y.receipt ∧ v.bill = some y.bill ∧
      row c.input.terminal false y.receipt = some v.output ∧ applyOk c.input.terminal := by
  unfold finish at done
  cases d : decideFee c with
  | abort => rw [d,publish] at done; contradiction
  | drop change =>
    rw [d,publish] at done
    obtain ⟨o,ok,rfl⟩ := Option.map_eq_some_iff.mp done
    exact .inl ⟨rfl,rfl,(RejectionOutput.accepted ok).2.2.2.2.1,rfl⟩
  | apply y =>
    rw [d,publish] at done
    obtain ⟨o,ok,t⟩ := Option.bind_eq_some_iff.mp done
    split at t
    · rename_i paid
      cases t
      obtain ⟨w,g,h⟩ := debited d
      exact .inr ⟨y,w,g,h,rfl,rfl,(RejectionOutput.accepted ok).2.2.2.2.1,rfl,ok,paid⟩
    · contradiction

theorem no_fallback (bad : c.input.source.intent.sponsor ≠
    some (c.choice.program,c.choice.revision)) : finish c = none := by
  simp [finish,decideFee,selected,bad,publish]

theorem rolled_back {b : FeeLimits.Bill} {w : Work} {g : Nat}
    (yes : selected c.input.source c.choice)
    (work : take c.input.source.exemption c.input.attempt (some c.input.meter) = .settle w)
    (clean : fresh c.input.source c.input.controls.overlay)
    (ok : c.input.controls.deferred = false) (quota : c.input.controls.quotaRejected = false)
    (gas : checkedGas w c.input.meter = some g)
    (price : RejectionPrice.plan c.input.source w g = .priced b)
    (denied : execute (host c) c.input.source c.choice (before c) c.input.controls.preparation
      (RejectionPrice.meter c.input.source w g) b = none) :
    decideFee c = .drop (c.input.source.exemption != .successOnly) := by
  have ordinary := (RejectionSource.chosen.mp work).1
  simp only [decideFee,work,yes,clean,ok,quota,gas,price,denied]
  simp [ordinary]

end SoraSwap.SponsorRejection
