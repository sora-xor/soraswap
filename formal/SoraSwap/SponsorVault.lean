/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SponsorMandate

/-! The physical balance and the program's claim commit together.
A missing vault reads as zero. The canonical row for a zero claim is
absent even when the program still has spend counters. -/
namespace SoraSwap.SponsorVault

open SigningFiles (Bytes)
open SponsorCapacity (Book)
open SponsorPayment (Store)
open SponsorMandate (Call Context accepts approved op)
open SponsorLocks (locked total Valid)
open FeeDecimal (fits Fits fits_iff)

variable {n : Nat}

def row (v : Nat) := if v = 0 then none else some v

def current (m : Book) (c : Call) := (m c.key.program c.key.asset).vault

def write (m : Book) (c : Call) (v : Nat) : Book :=
  fun p a => if p = c.key.program ∧ a = c.key.asset then {m p a with vault := v} else m p a

def credit (v q : Nat) := if fits (v + q) then some (v + q) else none

def release (h : Context n) (c : Call) (v : Nat) : Option Nat := do
  let old ← row v
  if c.amount ≤ old && fits (old - c.amount) then
    let reserve ← locked c.key h.usage h.leases
    if reserve ≤ old - c.amount then return old - c.amount else none
  else none

def adjust (h : Context n) (c : Call) (v : Nat) :=
  match c.action with
  | .fund => credit v c.amount
  | .withdraw => release h c v

def execute (h : Context n) (c : Call) (s : Store n) : Option (Store n) :=
  if accepts h c then
    let move := Ledger.step h.authorize s.ledger (op h c)
    match c.action with
    | .fund => do
        let next ← move
        let v ← credit (current s.book c) c.amount
        return ⟨write s.book c v,next⟩
    | .withdraw => do
        let v ← release h c (current s.book c)
        let next ← move
        return ⟨write s.book c v,next⟩
  else none

structure Posted (h : Context n) (c : Call) (s u : Store n) : Prop where
  permission : accepts h c
  movement : Ledger.step h.authorize s.ledger (op h c) = some u.ledger
  claim : adjust h c (current s.book c) = some (current u.book c)
  book : u.book = write s.book c (current u.book c)

variable {h : Context n} {c : Call} {s u : Store n} {m : Book} {v w : Nat}

theorem written (m : Book) (c : Call) (v : Nat) : current (write m c v) c = v := by
  simp [current,write]

theorem paired : execute h c s = some u ↔ Posted h c s u := by
  have eq : execute h c s = some u ↔ accepts h c ∧
      Ledger.step h.authorize s.ledger (op h c) = some u.ledger ∧
      ∃ v, adjust h c (current s.book c) = some v ∧ u.book = write s.book c v := by
    cases u
    cases act : c.action <;>
      simp [execute,act,adjust,Option.bind_eq_some_iff] <;> grind
  rw [eq]
  constructor
  · rintro ⟨ok,move,v,amt,book⟩
    refine ⟨ok,move,?_,?_⟩ <;> rw [book,written] <;> assumption
  · intro ok
    exact ⟨ok.permission,ok.movement,_,ok.claim,ok.book⟩

theorem releases : release h c v = some w ↔
    0 < v ∧ w + c.amount = v ∧ Fits w ∧
    ∃ r, locked c.key h.usage h.leases = some r ∧ r ≤ w := by
  by_cases z : v = 0
  · simp [release,row,z]
  · cases e : locked c.key h.usage h.leases <;>
      simp [release,row,z,e,fits_iff] <;> grind

theorem funded (ok : Posted h c s u) (act : c.action = .fund) :
    current u.book c = current s.book c + c.amount ∧ Fits (current u.book c) ∧
    row (current u.book c) = some (current u.book c) := by
  obtain ⟨_,_,_,_,_,_,_,pos,_⟩ := approved.mp ok.permission
  have claim := ok.claim
  simp [adjust,act,credit,fits_iff] at claim
  unfold row
  grind

theorem withdrawn (ok : Posted h c s u) (act : c.action = .withdraw) :
    current u.book c + c.amount = current s.book c ∧ Fits (current u.book c) ∧
    total c.key h.usage h.leases ≤ current u.book c ∧
    (∀ r ∈ h.leases, Valid c.key h.usage r) ∧
    (row (current u.book c) = none ↔ current s.book c = c.amount) := by
  have claim := ok.claim
  rw [adjust,act] at claim
  obtain ⟨_,eq,fit,r,scan,bound⟩ := releases.mp claim
  obtain ⟨valid,amount⟩ := SponsorLocks.exact scan
  exact ⟨eq,fit,by omega,valid,by simp [row]; omega⟩

theorem counters (ok : Posted h c s u) (p a : Bytes) :
    (u.book p a).spent = (s.book p a).spent := by
  rw [ok.book]
  simp [write]; split <;> rfl

theorem away (ok : Posted h c s u) {p a : Bytes}
    (other : p ≠ c.key.program ∨ a ≠ c.key.asset) : u.book p a = s.book p a := by
  rw [ok.book]
  simp [write]; grind

theorem abort (fail : accepts h c = false ∨
    Ledger.step h.authorize s.ledger (op h c) = none ∨
    adjust h c (current s.book c) = none) :
    execute h c s = none ∧ (execute h c s).getD s = s := by
  cases e : execute h c s with
  | none => simp
  | some v =>
    obtain ⟨ok,move,claim,_⟩ := paired.mp e
    grind

end SoraSwap.SponsorVault
