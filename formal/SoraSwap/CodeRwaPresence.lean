/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaShared

/-! Match every lookup on the selected trace against complete market
and ticket rows, the optional settlement window, and asset precision.
A duplicate request sees global ticket presence before checking quantity. -/
namespace SoraSwap.CodeRwaPresence
open CodeRwaMachine (Path Cell Event Result interpret target)
open CodeRwaSelect (Encoding select)
open CodeRwaDirectory (Directory Valid view config)
open CodePolicy (Loaded)
open Redemption (Action Config State)

variable {n m v : Nat}

structure Inputs where
  market : Bool
  ticket : Bool
  scale : Bool
  window : Bool

def available (u : Inputs) : Nat → Bool
  | 10 | 13 | 14 | 16 | 30 | 31 | 33 | 34 => u.ticket
  | 46 => u.market && u.window
  | _ => u.market

def matchesHost (u : Inputs) (p : Path) : Event → Bool
  | .lookup k =>
    match target k with
    | none => false
    | some i => p.present i == available u i
  | .definition a => a == .field 25 && p != .request .noDefinition && p.scale == u.scale
  | _ => true

def conforms (u : Inputs) (p : Path) :=
  (CodeRwaSpec.spec p).log.all (matchesHost u p)

def occupied (rows : Fin m → Bool) : Action m → Bool
  | .request i _ _ | .settle i | .cancel i => rows i
  | _ => false

def inputs (z : Encoding) (market ticket : Bool) : Inputs :=
  ⟨market,ticket,z.scale.isSome,z.window.isSome⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem selected (z : Encoding) (c : Config n) (s : State n m) (a : Fin n) (slot : Nat)
    (op : Action m) :
    conforms (inputs z true (occupied (fun i => (s.ticket i).isSome) op))
      (select z c s a slot op) = true := by
  cases op with
  | report | window =>
    simp only [occupied,select,CodeRwaSelect.report,CodeRwaSelect.window]
    repeat' first | rfl | split
  | settle i | cancel i =>
    cases found : s.ticket i <;>
      simp only [occupied,select,CodeRwaSelect.settle,CodeRwaSelect.cancel,found] <;>
      repeat' first | rfl | split
  | request i q =>
    simp only [occupied,select,CodeRwaSelect.request,inputs]
    cases (s.ticket i).isSome <;> simp only [Bool.false_eq_true,↓reduceIte]
    all_goals repeat' first | rfl | split
    all_goals cases z.scale.isSome <;> cases z.window.isSome <;> rfl

theorem issued (existsAlready : Bool) (price total : Nat) :
    conforms ⟨existsAlready,false,false,false⟩
      (CodeRwaSelect.issue existsAlready price total) = true := by
  cases existsAlready <;> simp only [CodeRwaSelect.issue,Bool.false_eq_true,↓reduceIte]
  all_goals repeat' first | rfl | split

def choice (z : Encoding) (d : Directory n m v) (k : Fin v) (a : Fin n) (slot : Nat)
    (op : Action m) : Path :=
  match d.markets (CodeRwaDirectory.target d k op) with
  | none => CodeRwaShared.missing d op
  | some w => select z (config d w) (view d w) a slot op

def current (z : Encoding) (d : Directory n m v) (k : Fin v) (op : Action m) : Inputs :=
  inputs z (d.markets (CodeRwaDirectory.target d k op)).isSome
    (occupied (fun i => (d.rows i).isSome) op)

theorem directory {d : Directory n m v} (valid : Valid d) (z : Encoding)
    (k : Fin v) (a : Fin n) (slot : Nat) (op : Action m) :
    conforms (current z d k op) (choice z d k a slot op) = true := by
  simp only [choice,current]
  cases found : d.markets (CodeRwaDirectory.target d k op) with
  | some w =>
    simpa [view] using selected z (config d w) (view d w) a slot op
  | none =>
    cases op with
    | settle i | cancel i =>
      cases row : d.rows i with
      | none => simp only [CodeRwaShared.missing,occupied,row]; rfl
      | some pair =>
        obtain ⟨j,t⟩ := pair
        obtain ⟨w,hit⟩ := valid.linked _ _ _ row
        simp [CodeRwaDirectory.target,CodeRwaDirectory.binding,row,hit] at found
    | _ => rfl

theorem observed {x : Loaded} {d : Directory n m v} {z : Encoding} {k : Fin v}
    {a : Fin n} {slot : Nat} {op : Action m} {r : Result}
    (ok : CodeRwaImage.Checked x) (valid : Valid d)
    (seen : CodeRwaShared.trace x.file z d k a slot op = some r) :
    let p := choice z d k a slot op
    let u := current z d k op
    (∀ key, Event.lookup key ∈ r.log →
      ∃ i, target key = some i ∧ p.present i = available u i) ∧
    (∀ asset, Event.definition asset ∈ r.log →
      (asset = .field 25 ∧ p ≠ .request .noDefinition) ∧ p.scale = z.scale.isSome) := by
  have eq : interpret x.file (choice z d k a slot op) = some r := by
    simp only [choice,CodeRwaShared.trace] at *
    cases f : d.markets (CodeRwaDirectory.target d k op) <;> rw [f] at seen <;> exact seen
  rw [CodeRwaTrace.image ok] at eq
  cases Option.some.inj eq
  have all := List.all_eq_true.mp (directory valid z k a slot op)
  constructor
  · intro key mem
    have hit := all _ mem
    simp only [matchesHost] at hit
    cases lookup : target key <;> rw [lookup] at hit
    · contradiction
    · exact ⟨_,rfl,beq_iff_eq.mp hit⟩
  · intro asset mem
    simpa [matchesHost,current,inputs] using all _ mem

end SoraSwap.CodeRwaPresence
