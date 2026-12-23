/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.RejectionMeter
import SoraSwap.FeeAssessment

/-! Eligibility and ownership of a completed rejection. Identifiers use
faithful equality, including retained parameter *identity*. The business
meter is closed before callbacks and removed before the fresh attempt. -/
namespace SoraSwap.RejectionSource

open SigningFiles (Bytes)
open FeeSchedule (max64)
open RejectionMeter (Event Work Meter)
open ManifestFees (Intent)

inductive Exemption where
  | charged | exempt | successOnly
  deriving DecidableEq

structure Owner where
  tx : Bytes
  proposal : Bytes
  network : Bytes
  lane : Nat
  space : Nat
  ordinal : Nat
  version : Nat
  deriving DecidableEq

structure Source where
  owner : Owner
  call : Bytes
  entry : Bytes
  authority : Bytes
  height : Nat
  bytes : Nat
  exemption : Exemption
  intent : Intent
  rates : FeeSchedule.Rates
  currency : Bytes
  pipelineAsset : Bytes
  rate : Option Nat

structure Fresh where
  owner : Owner
  worldSpace : Nat
  currentTx : Option Bytes
  call : Option Bytes
  entry : Option Bytes
  priorGas : Nat
  openMeter : Bool
  originalPolicy : Bool

def fresh (x : Source) (f : Fresh) :=
  x.owner == f.owner && x.owner.space == f.worldSpace &&
  f.currentTx == some x.owner.tx && f.call == some x.call &&
  f.priorGas == 0 && !f.openMeter && f.originalPolicy

def fragment (x : Source) (f : Fresh) (callbacksReady pendingTransfers triggerCompleted
    lifecycleEmpty : Bool) :=
  f.entry == some x.entry && callbacksReady && !pendingTransfers && !triggerCompleted && lifecycleEmpty

inductive Reason where
  | ordinary | internal | blockLimit | failedPenalty | outputLimit | deferred
  deriving DecidableEq

structure Attempt where
  reason : Reason
  signed : Bool
  effectLimit : Bool
  blockBefore : Nat
  completed : Nat
  recordGas : Nat
  deriving DecidableEq

def accountable (a : Attempt) := a.reason == .outputLimit || (a.reason == .ordinary && a.completed != 0)

def blockUsed (a : Attempt) :=
  if accountable a then min max64 (min max64 (a.blockBefore + a.completed) + a.recordGas)
  else a.blockBefore

def eligible (a : Attempt) := a.reason == .ordinary && a.signed && !a.effectLimit

inductive Selection where
  | abort | skip | settle (work : Work)
  deriving DecidableEq

def take (ex : Exemption) (a : Attempt) (m : Option Meter) : Selection :=
  if a.reason = .deferred then .abort else
  match m with
  | none => .skip
  | some meter =>
    if !meter.closed then .abort else
    match meter.work with
    | none => .skip
    | some w => if ex != .exempt && eligible a then .settle w else .skip

def consume (ex : Exemption) (a : Attempt) (m : Option Meter) : Selection × Option Meter :=
  (take ex a m,none)

def checkedGas (w : Work) (m : Meter) :=
  if w.gas + m.controller ≤ max64 then some (w.gas + m.controller) else none

variable {x : Source} {f : Fresh} {a : Attempt} {ex : Exemption}
    {m : Meter} {w : Work} {q : Nat}

theorem owner : fresh x f = true ↔
    x.owner = f.owner ∧ x.owner.space = f.worldSpace ∧ f.currentTx = some x.owner.tx ∧
    f.call = some x.call ∧ f.priorGas = 0 ∧ f.openMeter = false ∧ f.originalPolicy = true := by
  simp [fresh,and_assoc]

theorem clean {callbacks transfers triggers empty : Bool} :
    fragment x f callbacks transfers triggers empty = true ↔
      f.entry = some x.entry ∧ callbacks = true ∧ transfers = false ∧
      triggers = false ∧ empty = true := by
  simp [fragment,and_assoc]

theorem chosen : take ex a (some m) = .settle w ↔
    a.reason = .ordinary ∧ a.signed = true ∧ a.effectLimit = false ∧
    m.closed = true ∧ m.work = some w ∧ ex ≠ .exempt := by
  unfold take
  cases h : m.work <;> simp [eligible] <;> grind

theorem once {before : Option Meter} (ok : (consume ex a before).1 = .settle w)
    (later : Attempt) (e : Exemption) (work : Work) :
    before.isSome ∧ (consume e later (consume ex a before).2).1 ≠ .settle work := by
  cases before <;> simp [consume,take] at ok ⊢ <;> grind

theorem no_work (missing : m.work = none) (closed : m.closed = true)
    (complete : a.reason ≠ .deferred) : take ex a (some m) = .skip := by
  simp [take,complete,closed,missing]

theorem accountable_gas (ordinary : a.reason = .ordinary) (positive : a.completed ≠ 0) :
    blockUsed a = min max64 (a.blockBefore + a.completed + a.recordGas) := by
  simp [blockUsed,accountable,ordinary,positive]
  omega

theorem effect_limit (limited : a.effectLimit = true) (ordinary : a.reason = .ordinary)
    (closed : m.closed = true) (positive : a.completed ≠ 0) :
    take ex a (some m) = .skip ∧
    blockUsed a = min max64 (a.blockBefore + a.completed + a.recordGas) := by
  exact ⟨by cases h : m.work <;> simp [take,h,ordinary,closed,eligible,limited],
    accountable_gas ordinary positive⟩

theorem gas : checkedGas w m = some q ↔ w.gas + m.controller ≤ max64 ∧
    q = w.gas + m.controller := by
  simp [checkedGas,eq_comm]

theorem basis {cap : Option Nat} {es : List Event}
    (ran : RejectionMeter.run cap RejectionMeter.start es = some m)
    (sel : take ex a (some m) = .settle w) (sum : checkedGas w m = some q) :
    (RejectionMeter.direct es).any RejectionMeter.attempted = true ∧
    w.count = ((RejectionMeter.direct es).map RejectionMeter.count).sum ∧
    q = ((RejectionMeter.direct es).map RejectionMeter.charge).sum +
      ((RejectionMeter.direct es).map RejectionMeter.controller).sum ∧ q ≤ max64 := by
  have work := (chosen.mp sel).2.2.2.2.1
  obtain ⟨_,used,count,record,someWork⟩ := RejectionMeter.measured ran
  simp [RejectionMeter.used,work] at used count someWork
  obtain ⟨small,rfl⟩ := gas.mp sum
  exact ⟨List.any_eq_true.mpr someWork,count,by rw [used,record],small⟩

theorem output_limit (limited : a.reason = .outputLimit) (closed : m.closed = true) :
    take ex a (some m) = .skip ∧
    blockUsed a = min max64 (a.blockBefore + a.completed + a.recordGas) := by
  constructor
  · cases h : m.work <;> simp [take,h,closed,eligible,limited]
  · simp [blockUsed,accountable,limited]; omega

end SoraSwap.RejectionSource
