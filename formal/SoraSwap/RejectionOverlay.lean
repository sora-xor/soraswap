/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.RejectionWrites

/-! ExecutionFeeSettlement for an authority payer, specialized to a
fresh, source-bound overlay. A charge error can change the rejection
diagnostic. An owner error or local refusal cannot produce a verdict.
The only staged state comes from the original pre-fee ledger. -/
namespace SoraSwap.RejectionOverlay

open RejectionSource (Source Attempt Fresh take fresh checkedGas fragment)
open RejectionMeter (Work Meter Record)
open RejectionPrice (plan)
open RejectionWrites (stage Preparation)
open FeeLedger (Layout)
open Ledger (State Admit)
open FeeLimits (Bill)

structure Controls where
  overlay : Fresh
  preparation : Preparation
  deferred : Bool
  quotaRejected : Bool
  controllerOk : Bool
  sourceUnchanged : Bool
  callbacksReady : Bool
  transfers : Bool
  triggerCompleted : Bool
  lifecycleEmpty : Bool

def intact (x : Source) (h : Controls) :=
  h.sourceUnchanged && fragment x h.overlay h.callbacksReady h.transfers
    h.triggerCompleted h.lifecycleEmpty

variable {n : Nat}

structure Posting (n : Nat) where
  work : Work
  gas : Nat
  bill : Bill
  ledger : State n
  controller : Option Record

inductive Decision (n : Nat) where
  | abort
  | discard (replaceReason : Bool)
  | funded (p : Posting n)

def attempt (x : Source) (h : Controls) (l : Layout n) (auth : Admit n) (s : State n)
    (m : Meter) (w : Work) : Decision n :=
  if !fresh x h.overlay || h.deferred || h.quotaRejected || x.intent.sponsor.isSome then .abort
  else match checkedGas w m with
  | none => .abort
  | some q =>
    match plan x w q with
    | .invalid => .discard true
    | .free => .discard false
    | .priced b =>
      match stage x l auth s b h.preparation with
      | none => .discard (x.exemption != .successOnly)
      | some t =>
        if (m.authority.isNone || h.controllerOk) && intact x h then
          .funded ⟨w,q,b,t,m.authority⟩
        else .abort

def decideFee (x : Source) (a : Attempt) (h : Controls) (l : Layout n) (auth : Admit n)
    (s : State n) (m : Meter) : Decision n :=
  match take x.exemption a (some m) with
  | .abort => .abort
  | .skip => .discard false
  | .settle w => attempt x h l auth s m w

structure Funded (x : Source) (a : Attempt) (h : Controls) (l : Layout n) (auth : Admit n)
    (s : State n) (m : Meter) (p : Posting n) : Prop where
  selected : take x.exemption a (some m) = .settle p.work
  bound : fresh x h.overlay = true
  localOk : h.deferred = false
  quota : h.quotaRejected = false
  direct : x.intent.sponsor = none
  gas : checkedGas p.work m = some p.gas
  price : plan x p.work p.gas = .priced p.bill
  writes : stage x l auth s p.bill h.preparation = some p.ledger
  authority : p.controller = m.authority
  restored : m.authority.isNone ∨ h.controllerOk
  capture : intact x h = true

variable {x : Source} {a : Attempt} {h : Controls} {l : Layout n} {auth : Admit n}
    {s : State n} {m : Meter} {p : Posting n} {w : Work} {b : Bill} {q : Nat}

theorem exact : decideFee x a h l auth s m = .funded p ↔ Funded x a h l auth s m p := by
  constructor
  · intro ok
    unfold decideFee at ok
    split at ok <;> try contradiction
    rename_i w sel
    unfold attempt at ok
    split at ok
    · contradiction
    rename_i checks
    simp at checks
    split at ok
    · contradiction
    rename_i q gas
    split at ok <;> try contradiction
    rename_i b price
    split at ok
    · contradiction
    rename_i t write
    split at ok
    · rename_i pass
      cases ok
      simp only [Bool.and_eq_true,Bool.or_eq_true] at pass
      exact ⟨sel,checks.1.1.1,checks.1.1.2,checks.1.2,checks.2,gas,price,write,rfl,pass.1,pass.2⟩
    · contradiction
  · rintro ⟨sel,source,ready,quota,direct,gas,price,write,controller,restored,cap⟩
    rcases p with ⟨w,q,b,t,r⟩
    dsimp only at controller
    subst r
    simp [decideFee,sel,attempt,source,ready,quota,direct,gas,price,write,cap]
    simp at restored
    exact fun notNone => restored.resolve_left notNone

theorem refused (sel : take x.exemption a (some m) = .settle w)
    (bad : fresh x h.overlay = false ∨ h.deferred = true ∨ h.quotaRejected = true ∨
      checkedGas w m = none) : decideFee x a h l auth s m = .abort := by
  simp only [decideFee,sel,attempt]
  split <;> simp_all <;> grind

theorem rolled_back (sel : take x.exemption a (some m) = .settle w)
    (source : fresh x h.overlay) (localOk : h.deferred = false)
    (quota : h.quotaRejected = false) (direct : x.intent.sponsor = none)
    (gas : checkedGas w m = some q) (price : plan x w q = .priced b)
    (failed : stage x l auth s b h.preparation = none) :
    decideFee x a h l auth s m = .discard (x.exemption != .successOnly) := by
  simp [decideFee,sel,attempt,source,localOk,quota,direct,gas,price,failed]

theorem fragment_ok (ok : Funded x a h l auth s m p) :
    h.sourceUnchanged = true ∧ h.overlay.entry = some x.entry ∧ h.callbacksReady = true ∧
    h.transfers = false ∧ h.triggerCompleted = false ∧ h.lifecycleEmpty = true := by
  simpa [intact,RejectionSource.clean] using ok.capture

theorem charge (ok : Funded x a h l auth s m p) (rates : FeeSchedule.policy x.rates) :
    p.gas = p.work.gas + m.controller ∧
    p.bill.nexusAmount = RejectionPrice.root x p.work p.gas ∧
    FeeLimits.allowed x.intent.limits p.bill = true ∧
    Ledger.run auth s (FeeLedger.ops l none p.bill) = some p.ledger := by
  obtain ⟨small,gas⟩ := RejectionSource.gas.mp ok.gas
  obtain ⟨cover,_,actual⟩ := RejectionWrites.exact.mp ok.writes
  exact ⟨gas,(RejectionPrice.root_amount rates (gas.symm ▸ small) ok.price).1,cover,actual⟩

end SoraSwap.RejectionOverlay
