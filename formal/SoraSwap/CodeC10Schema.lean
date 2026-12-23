/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Literals

/-! Word widths for the CS1 types in the admitted C10 bundle. Parse only
the reviewed node encodings. Products concatenate their children's words.
A list has one handle regardless of the width of the element type. -/
namespace SoraSwap.CodeC10Schema
open CodeC10Header (Header next part)
open NoritoChecksum (Bytes little)
open CodeRouteRecord (identifier sized vector)

inductive Node where
  | leaf (kind : Nat)
  | unit
  | product (count : Nat)
  | list (capacity : Nat)
  deriving DecidableEq, Repr

def fields := ["owner","bin","shares","debt_base","debt_quote","credit_base","credit_quote"]

def position : Bytes :=
  [0] ++ identifier "DlmmPool::Position" ++ vector (fields.map identifier)

def drop (h : Header) (n : Nat) : Header := ⟨h.size - n,h.raw >>> (8*n)⟩

def node (h : Header) : Option (Node × Header) := do
  guard (0 < h.size)
  let tag := part h.raw 0 1
  let k := part h.raw 1 1
  if tag = 5 then
    guard (2 ≤ h.size ∧ k ≤ 13)
    return (.leaf k,drop h 2)
  else if tag = 6 then return (.unit,drop h 1)
  else if tag = 1 then
    let n := part h.raw 1 4
    guard (5 ≤ h.size ∧ 2 ≤ n)
    return (.product n,drop h 5)
  else if tag = 4 then
    guard (2 ≤ h.size ∧ 1 ≤ k ∧ k ≤ 64)
    return (.list k,drop h 2)
  else if tag = 0 then
    guard (position.length ≤ h.size ∧ part h.raw 0 position.length = NoritoChecksum.read position)
    return (.product fields.length,drop h position.length)
  else none

def parse : Nat → Header → Option (List Node)
  | 0,h => if h.size = 0 then some [] else none
  | n+1,h => do
    let (v,t) ← node h
    return v :: (← parse n t)

def forest (h : Header) : Option (List Node) :=
  let count := part h.raw 4 8
  if 12 ≤ h.size ∧ part h.raw 0 4 = 0x315343 ∧ count ≤ h.size - 12 then
    parse count (drop h 12)
  else none

def combine : Node → List Nat → Option (List Nat)
  | .product n,ws =>
    if n ≤ ws.length then some ((ws.take n).sum :: ws.drop n) else none
  | .list _,[] => none
  | .list _,_::ws => some (1::ws)
  | .leaf _,ws | .unit,ws => some (1::ws)

def widths : List Node → Option (List Nat)
  | [] => some []
  | v::vs => (widths vs).bind (combine v)

def measure (h : Header) := (forest h).bind widths


/-- A stack of complete type widths for a prefix-encoded forest. -/
inductive Widths : List Node → List Nat → Prop where
  | empty : Widths [] []
  | leaf {xs ws} (k : Nat) : Widths xs ws → Widths (.leaf k::xs) (1::ws)
  | unit {xs ws} : Widths xs ws → Widths (.unit::xs) (1::ws)
  | list {xs w ws} (k : Nat) : Widths xs (w::ws) → Widths (.list k::xs) (1::ws)
  | product {xs args ws} : Widths xs (args++ws) →
      Widths (.product args.length::xs) (args.sum::ws)

theorem complete {vs ws} : Widths vs ws → widths vs = some ws := by
  intro ok
  induction ok with
  | empty => rfl
  | _ => simp [widths, *,combine]

theorem sound {vs ws} : widths vs = some ws → Widths vs ws := by
  induction vs generalizing ws with
  | nil =>
    intro eq
    cases Option.some.inj eq
    exact .empty
  | cons v vs ih =>
    rw [widths]
    intro h
    obtain ⟨children,seen,join⟩ := Option.bind_eq_some_iff.mp h
    cases v with
    | leaf k => cases Option.some.inj join; exact .leaf k (ih seen)
    | unit => cases Option.some.inj join; exact .unit (ih seen)
    | list k =>
      cases children with
      | nil => contradiction
      | cons _ _ => cases Option.some.inj join; exact .list k (ih seen)
    | product n =>
      rw [combine] at join
      split at join
      · rename_i bound
        cases Option.some.inj join
        have whole : Widths vs (children.take n ++ children.drop n) := by
          rw [List.take_append_drop]; exact ih seen
        simpa only [List.length_take_of_le bound] using Widths.product whole
      · contradiction

theorem measured {h ws} : measure h = some ws ↔ ∃ vs, forest h = some vs ∧ Widths vs ws := by
  simp only [measure,Option.bind_eq_some_iff]
  exact exists_congr fun _ => and_congr_right fun _ => ⟨sound,complete⟩

end SoraSwap.CodeC10Schema
