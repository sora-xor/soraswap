/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FeeDecimal
import SoraSwap.SigningFiles

/-! Withdrawal scans every verified allocation, in storage order.
A missing usage cell denotes zero. A malformed one fails its read.
Only a decoded, live allocation for this vault needs usage reads. -/
namespace SoraSwap.SponsorLocks

open SigningFiles (Bytes)
open FeeDecimal (fits Fits fits_iff)

structure Key where
  program : Bytes
  asset : Bytes
  height : Nat

structure Row where
  program : Bytes
  asset : Bytes
  expiry : Nat
  id : Bytes
  allocation : Nat

abbrev Rows := List (Option Row)

inductive Read where
  | bad | missing | quantity (amount : Nat)

def value : Read → Option Nat
  | .bad => none
  | .missing => some 0
  | .quantity n => some n

structure Usage where
  executed : Bytes → Read
  settled : Bytes → Read

def live (k : Key) (x : Row) :=
  x.program = k.program ∧ x.asset = k.asset ∧ k.height ≤ x.expiry

instance (k : Key) (x : Row) : Decidable (live k x) := by unfold live; infer_instance

def spent (u : Usage) (x : Row) :=
  max ((value (u.executed x.id)).getD 0) ((value (u.settled x.id)).getD 0)

def remaining (k : Key) (u : Usage) : Option Row → Nat
  | none => 0
  | some x => if live k x then x.allocation - spent u x else 0

def total (k : Key) (u : Usage) (xs : Rows) := (xs.map (remaining k u)).sum

def Valid (k : Key) (u : Usage) : Option Row → Prop
  | none => False
  | some x => live k x →
      (value (u.executed x.id)).isSome ∧ (value (u.settled x.id)).isSome ∧
      spent u x ≤ x.allocation ∧ Fits (x.allocation - spent u x)

def add (k : Key) (u : Usage) (acc : Nat) (row : Option Row) : Option Nat := do
  let x ← row
  if live k x then
    let e ← value (u.executed x.id)
    let s ← value (u.settled x.id)
    let v := x.allocation - max e s
    if max e s ≤ x.allocation && fits v && fits (acc + v) then return acc + v
    else none
  else return acc

def scan (k : Key) (u : Usage) (acc : Nat) (xs : Rows) :=
  xs.foldlM (add k u) acc

def locked (k : Key) (u : Usage) := scan k u 0

variable {k : Key} {u v : Usage} {acc n : Nat} {r : Option Row} {xs : Rows}

theorem one (ok : add k u acc r = some n) :
    Valid k u r ∧ n = acc + remaining k u r := by
  cases r with
  | none => contradiction
  | some x =>
    by_cases h : live k x
    · cases e : value (u.executed x.id) <;> cases s : value (u.settled x.id) <;>
        simp [add,h,e,s,Valid,spent,remaining,fits_iff] at ok ⊢
      grind
    · simp [add,h,Valid,remaining] at ok ⊢; exact ok.symm

theorem checked (ok : scan k u acc xs = some n) :
    (∀ r ∈ xs, Valid k u r) ∧ n = acc + total k u xs := by
  induction xs generalizing acc with
  | nil => simp [scan,total] at ok ⊢; exact ok.symm
  | cons r rs ih =>
    obtain ⟨mid,step,tail⟩ := Option.bind_eq_some_iff.mp
      (show (add k u acc r).bind (fun m => scan k u m rs) = some n from ok)
    obtain ⟨first,eq⟩ := one step
    obtain ⟨rest,done⟩ := ih tail
    simp [first,done,eq,total,Nat.add_assoc]
    exact rest

theorem exact (ok : locked k u xs = some n) :
    (∀ r ∈ xs, Valid k u r) ∧ n = total k u xs := by
  simpa using checked ok

theorem allocation (ok : locked k u xs = some n) {x : Row}
    (mem : some x ∈ xs) (h : live k x) :
    ∃ e s, value (u.executed x.id) = some e ∧ value (u.settled x.id) = some s ∧
      max e s + remaining k u (some x) = x.allocation ∧ remaining k u (some x) ≤ n := by
  obtain ⟨valid,sum⟩ := exact ok
  obtain ⟨a,b,c,_⟩ := valid (some x) mem h
  obtain ⟨e,ex⟩ := Option.isSome_iff_exists.mp a
  obtain ⟨s,se⟩ := Option.isSome_iff_exists.mp b
  refine ⟨e,s,ex,se,?_,?_⟩
  · simp [spent,ex,se] at c
    simp [remaining,h,spent,ex,se]; omega
  · rw [sum]
    obtain ⟨before,after,eq⟩ := List.append_of_mem mem
    simp [total,eq]
    omega

def Agree (k : Key) (xs : Rows) (u v : Usage) :=
  ∀ x, some x ∈ xs → live k x →
    value (u.executed x.id) = value (v.executed x.id) ∧
    value (u.settled x.id) = value (v.settled x.id)

theorem unchanged (same : Agree k xs u v) : scan k u acc xs = scan k v acc xs := by
  induction xs generalizing acc with
  | nil => rfl
  | cons r rs ih =>
    have head : add k u acc r = add k v acc r := by
      cases r with
      | none => rfl
      | some x =>
        by_cases h : live k x
        · obtain ⟨a,b⟩ := same x (by simp) h
          simp [add,h,a,b]
        · simp [add,h]
    change (add k u acc r).bind (fun m => scan k u m rs) =
      (add k v acc r).bind (fun m => scan k v m rs)
    rw [head]
    exact congrArg (Option.bind _) (funext fun _ => ih fun x mem => same x (by simp [mem]))

end SoraSwap.SponsorLocks
