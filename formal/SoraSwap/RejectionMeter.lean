/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FeeSchedule
import SoraSwap.SigningFiles

/-! Direct work retained by the failed signed transaction. The block's
completed work can also include callbacks. Reservation checks see the
block usage and direct work as of the reservation. -/
namespace SoraSwap.RejectionMeter

open SigningFiles (Bytes)
open FeeSchedule (max64)

structure Room where
  limit : Nat
  before : Nat
  used : Nat

structure Record where
  authority : Bytes
  controller : Bytes
  gas : Nat
  deriving DecidableEq

structure Work where
  count : Nat
  gas : Nat
  deriving DecidableEq

structure Meter where
  work : Option Work
  authority : Option Record
  controller : Nat
  instruction : Nat
  closed : Bool
  deriving DecidableEq

inductive Event where
  | reserve (r : Room) (a : Record)
  | nested (r : Room) (gas : Nat)
  | native (count gas : Nat)
  | vm (gas : Nat)
  | close

def start : Meter := ⟨none,none,0,0,false⟩

def fits (remaining : Nat) : List Nat → Bool
  | [] => true
  | q :: qs => decide (q ≤ remaining) && fits (remaining - q) qs

def room (r : Room) (q : Nat) :=
  q == 0 || r.limit == 0 || fits r.limit [r.before,r.used,q]

def used (m : Meter) := (m.work.getD ⟨0,0⟩).gas

def step (cap : Option Nat) (m : Meter) (e : Event) : Option Meter :=
  if m.closed then some m else
  match e with
  | .reserve r a =>
    let q := m.controller + a.gas
    if m.authority.isNone && m.work.isNone && decide (q ≤ max64) && room r q then
      some {m with authority := some a, controller := q}
    else none
  | .nested r g =>
    let instr := m.instruction + g
    let q := m.controller + g
    if decide (instr ≤ max64) && cap.all (fun k => decide (used m + instr ≤ k)) &&
        decide (q ≤ max64) && room r q then
      some {m with instruction := instr, controller := q}
    else none
  | .native count gas =>
    if m.work.isNone && decide (count ≤ max64 ∧ gas ≤ max64) then
      some {m with work := some ⟨count,gas⟩}
    else none
  | .vm gas =>
    let w := m.work.getD ⟨0,0⟩
    if w.gas + gas ≤ max64 then
      some {m with work := some {w with gas := w.gas + gas}}
    else none
  | .close => some {m with closed := true}

def run (cap : Option Nat) (m : Meter) : List Event → Option Meter
  | [] => some m
  | e :: es => (step cap m e).bind fun t => run cap t es

def charge : Event → Nat
  | .native _ q | .vm q => q
  | _ => 0

def count : Event → Nat
  | .native n _ => n
  | _ => 0

def controller : Event → Nat
  | .reserve _ a => a.gas
  | .nested _ q => q
  | _ => 0

def attempted : Event → Bool
  | .native .. | .vm .. => true
  | _ => false

def direct : List Event → List Event
  | [] => []
  | .close :: _ => []
  | e :: es => e :: direct es

def Consistent (m : Meter) :=
  m.controller = m.instruction + ((m.authority.map Record.gas).getD 0) ∧
  m.controller ≤ max64 ∧ used m ≤ max64

variable {cap : Option Nat} {m t : Meter} {e : Event} {es : List Event}

theorem fits_iff (qs : List Nat) (bound : Nat) : fits bound qs = true ↔ qs.sum ≤ bound := by
  induction qs generalizing bound with
  | nil => simp [fits]
  | cons q qs ih => simp [fits,ih]; omega

theorem reserve {r : Room} {a : Record} (live : m.closed = false)
    (ok : step cap m (.reserve r a) = some t) :
    m.work = none ∧ m.authority = none ∧ t.authority = some a ∧ t.work = none ∧
    t.controller = m.controller + a.gas := by
  simp [step,live] at ok
  grind

theorem cap_at_write {r : Room} {g k : Nat} (live : m.closed = false)
    (ok : step (some k) m (.nested r g) = some t) :
    used m + t.instruction ≤ k ∧ t.controller = m.controller + g ∧
    (0 < t.controller → 0 < r.limit → r.before + r.used + t.controller ≤ r.limit) := by
  simp [step,room,live,fits_iff] at ok
  grind

theorem invariant (ok : step cap m e = some t) (prior : Consistent m) : Consistent t := by
  by_cases closed : m.closed = true
  · simp [step,closed] at ok
    exact ok ▸ prior
  cases e with
  | close => simp [step,closed] at ok; subst t; exact prior
  | _ =>
    simp [step,closed] at ok
    obtain ⟨h,rfl⟩ := ok
    simp [Consistent,used] at prior ⊢
    grind

theorem stable (closed : m.closed = true) (cap : Option Nat) (es : List Event) :
    run cap m es = some m := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [run,step,closed,ih]

theorem history (live : m.closed = false) (ok : run cap m es = some t) :
    used t = used m + ((direct es).map charge).sum ∧
    (t.work.getD ⟨0,0⟩).count = (m.work.getD ⟨0,0⟩).count + ((direct es).map count).sum ∧
    t.controller = m.controller + ((direct es).map controller).sum ∧
    t.work.isSome = (m.work.isSome || (direct es).any attempted) := by
  induction es generalizing m with
  | nil => cases ok; simp [direct]
  | cons e es ih =>
    obtain ⟨v,h,tail⟩ := Option.bind_eq_some_iff.mp ok
    cases e with
    | close =>
      simp [step,live] at h
      subst v
      rw [stable rfl] at tail
      cases tail
      simp [direct,used]
    | _ =>
      simp [step,live] at h
      have back := ih (m := v) (by rw [← h.2]) tail
      obtain ⟨pre,rfl⟩ := h
      simp [used,direct,count,charge,controller,attempted] at back ⊢
      grind

theorem checked (ok : run cap m es = some t) (prior : Consistent m) : Consistent t := by
  induction es generalizing m with
  | nil => cases ok; exact prior
  | cons e es ih =>
    obtain ⟨v,h,tail⟩ := Option.bind_eq_some_iff.mp ok
    exact ih tail (invariant h prior)

theorem measured (ok : run cap start es = some t) :
    Consistent t ∧ used t = ((direct es).map charge).sum ∧
    (t.work.getD ⟨0,0⟩).count = ((direct es).map count).sum ∧
    t.controller = ((direct es).map controller).sum ∧ t.work.isSome = (direct es).any attempted := by
  exact ⟨checked ok (by simp [Consistent,used,start]),by
    simpa [start,used] using history rfl ok⟩

end SoraSwap.RejectionMeter
