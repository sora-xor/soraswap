/- SPDX-License-Identifier: Apache-2.0 -/
import Std

/-! Observable state at a private numeric call boundary. Addresses here
    are word offsets relative to the caller's stack pointer. -/
namespace SoraSwap.PrivateFrame

variable {W R : Type}

abbrev Memory (W : Type) := Nat → W

/-- Copy the checked result table into the calling frame in ABI order. -/
def publish (mem : Memory W) (start : Nat) : List W → Memory W
  | [] => mem
  | w :: ws => publish (fun i => if i = start then w else mem i) (start+1) ws

theorem outside (mem : Memory W) (start i : Nat) (ws : List W)
    (away : i < start ∨ start + ws.length ≤ i) :
    publish mem start ws i = mem i := by
  induction ws generalizing start mem with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.length_cons] at away
    rw [publish, ih _ _ (by omega), ite_eq_right (by omega)]

theorem field (mem : Memory W) (start : Nat) (ws : List W)
    (i : Nat) (hi : i < ws.length) :
    publish mem start ws (start + i) = ws[i] := by
  induction ws generalizing start mem i with
  | nil => simp at hi
  | cons w ws ih =>
    cases i with
    | zero => rw [Nat.add_zero, publish, outside _ _ _ _ (.inl (by omega)), ite_eq_left rfl]; rfl
    | succ i =>
      rw [publish, show start + i.succ = start + 1 + i by omega]
      exact ih _ _ i (by simpa using hi)

structure Tables (args results : Nat) where
  capacity : Nat
  input : Nat
  output : Nat
  inputsFit : input + args ≤ capacity
  resultsFit : output + results ≤ capacity
  disjoint : input + args ≤ output ∨ output + results ≤ input

theorem isolated {n : Nat} (mem : Memory W) (ws : List W)
    (t : Tables n ws.length) :
    (∀ i, i < n → publish mem t.output ws (t.input + i) = mem (t.input + i)) ∧
    (∀ i, t.capacity ≤ i → publish mem t.output ws i = mem i) ∧
    (∀ i (h : i < ws.length), publish mem t.output ws (t.output + i) = ws[i]) := by
  refine ⟨?_, ?_, field mem t.output ws⟩
  · intro i hi
    have := t.disjoint
    exact outside _ _ _ _ (by omega)
  · intro i hi
    exact outside _ _ _ _ (.inr (Nat.le_trans t.resultsFit hi))

abbrev Reg := Fin 256
abbrev File (W : Type) := Reg → W

/-- r0, link and stack are checked separately by the machine.
    The remaining entries are the callee-saved registers. -/
def keep (r : Reg) : Bool := decide (r.val ≤ 9 ∨ r.val = 23 ∨ r.val = 24 ∨ r.val = 31)

/-- A scratch register may have any concrete value at the boundary.
    The partial file also carries opaque words through spills and copies. -/
def replay (before : File W) (address count : W) : File (Option W) :=
  fun r => if keep r then some (before r)
    else if r = 10 then some address else if r = 11 then some count else none

def Agrees (known : File (Option W)) (actual : File W) : Prop :=
  ∀ r w, known r = some w → actual r = w

theorem restored (before after : File W) (address count : W)
    (stable : ∀ r, keep r → after r = before r)
    (ptr : after 10 = address) (size : after 11 = count) :
    Agrees (replay before address count) after := by
  intro r w h
  unfold replay at h
  split at h
  · exact (stable r (by assumption)).trans (Option.some.inj h)
  · split at h
    · subst r
      exact ptr.trans (Option.some.inj h)
    · split at h
      · subst r
        exact size.trans (Option.some.inj h)
      · contradiction

def put {α : Type} (f : File α) (r : Reg) (w : α) : File α :=
  fun j => if j = r ∧ r ≠ 0 then w else f j

theorem update {known : File (Option W)} {actual : File W}
    (h : Agrees known actual) (r : Reg) (v : Option W) (w : W)
    (ok : ∀ x, v = some x → w = x) : Agrees (put known r v) (put actual r w) := by
  intro j x hx
  by_cases hj : j = r ∧ r ≠ 0
  · simpa [put, hj] using ok x (by simpa [put, hj] using hx)
  · simpa [put, hj] using h j x (by simpa [put, hj] using hx)

/-- Subsequent reads may influence which word is read or overwritten
    next. Reading an opaque word has no successful symbolic evaluation. -/
inductive Trace (W R : Type) where
  | finish (r : R)
  | read (r : Reg) (next : W → Trace W R)
  | copy (dst src : Reg) (next : Trace W R)
  | write (dst : Reg) (value : W) (next : Trace W R)

def concrete (f : File W) : Trace W R → R
  | .finish x => x
  | .read r k => concrete f (k (f r))
  | .copy d s k => concrete (put f d (f s)) k
  | .write d w k => concrete (put f d w) k

def checked (f : File (Option W)) : Trace W R → Option R
  | .finish x => some x
  | .read r k => (f r).bind fun w => checked f (k w)
  | .copy d s k => checked (put f d (f s)) k
  | .write d w k => checked (put f d (some w)) k

theorem continuation {known : File (Option W)} {actual : File W} {x : R}
    (h : Agrees known actual) (p : Trace W R) (ok : checked known p = some x) :
    concrete actual p = x := by
  induction p generalizing actual known with
  | finish => exact Option.some.inj ok
  | read r k ih =>
    rw [checked] at ok
    cases hr : known r with
    | none => simp [hr] at ok
    | some w =>
      rw [concrete, h r w hr]
      exact ih w h (by simpa [hr] using ok)
  | copy d s k ih => exact ih (update h d (known s) (actual s) (h s)) ok
  | write d w k ih => exact ih (update h d (some w) w fun _ => Option.some.inj) ok

theorem opaque_control (before : File W) (address count : W) :
    checked (replay before address count) (.copy 2 12 (.read 2 (.finish ·))) = (none : Option W) := by
  rfl

end SoraSwap.PrivateFrame
