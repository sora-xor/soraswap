/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionReads

/-! A stable read plan cannot depend on any instruction omitted by the
    auction read interpreter, even when the omitted instructions are filled
    with arbitrary words. This is specific to the successful host model. -/
namespace SoraSwap.AuctionStable
open AuctionReads
open AuctionScan (Table)

abbrev Code := Nat → Option Nat

def Extends (small large : Code) :=
  ∀ pc w, small pc = some w → large pc = some w

theorem monotone {small large : Code} (agrees : Extends small large)
    {s : State} {fuel : Nat} {out : Exit} (ok : execute small s fuel = some out) :
    execute large s fuel = some out := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ n ih =>
    rw [execute] at ok ⊢
    by_cases stop : s.pc = 6243 ∨ s.pc = 6204
    · simp only [stop,ite_true] at ok ⊢
      exact ok
    cases fetched : small s.pc with
    | none => simp [stop,fetched] at ok
    | some w =>
      simp only [stop,ite_false,fetched,agrees _ _ fetched,bind,Option.bind] at ok ⊢
      by_cases abort : w = 0x60000004
      · simp only [abort,ite_true] at ok ⊢
        exact ok
      simp only [abort,ite_false] at ok ⊢
      cases h : step s w with
      | none => simp [h] at ok
      | some u =>
        simp only [h] at ok ⊢
        exact ih ok

def fallback : List Nat :=
  [2922,2937,2950,2951,2952,2953,2954,2955,2956,2957,2958,2959,
   6001,6016,6160,6161,6162,6163,6164,6165,6166,6167,6168,6169]

theorem absent : fallback.all (fun j => (program j).isNone) = true := by decide +kernel

def patch (other : Code) : Code := fun pc => if pc ∈ fallback then other pc else program pc

theorem patch_extends (other : Code) : Extends program (patch other) := by
  intro pc w present
  have off : pc ∉ fallback := by
    intro h
    have empty := List.all_eq_true.mp absent pc h
    simp [present] at empty
  simp [patch,off,present]

def Stable (xs : Reads) := ∀ f a b, (f,a) ∈ xs → (f,b) ∈ xs → a = b

theorem stable (t : Table) (missing : Nat → Bool) (k j : Nat) :
    Stable (requests t missing k j) := by
  unfold requests
  split
  · simp [Stable] <;> grind
  split
  · split <;> simp [Stable,named] <;> grind
  split
  · simp [Stable,live,named]
    grind
  split
  · simp [Stable,owned,live,named]
    grind
  split <;> simp [Stable,stored,owned,live,named] <;> grind

theorem supported (t : Table) (missing : Nat → Bool) (k j : Nat) :
    ∃ x, trace (requests t missing k j) = some x := by
  unfold requests
  split
  · exact ⟨_,missing_index⟩
  split
  · split
    · exact ⟨_,absent_status⟩
    exact ⟨_,inactive⟩
  split
  · exact ⟨_,missing_owner⟩
  split
  · exact ⟨_,missing_epoch⟩
  split
  · exact ⟨_,eligible⟩
  exact ⟨_,foreign⟩

theorem irrelevant (t : Table) (missing : Nat → Bool) (k j : Nat) (other : Code) :
    let xs := requests t missing k j
    execute (patch other) (start xs) 256 = trace xs := by
  obtain ⟨x,h⟩ := supported t missing k j
  dsimp only
  rw [h]
  exact monotone (patch_extends other) h

end SoraSwap.AuctionStable
