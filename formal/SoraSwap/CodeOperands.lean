/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRegisters

/-!
For these nested calls r10 is a Blob read from one named storage slot.
The contract binding in r11 is a literal. The argument table is absent
or allocated once and filled in slot order. The result is frame-relative.
These are operand origins. The contents of the slot, successful memory
accesses and adequate stack space are separate execution assumptions.
-/
namespace SoraSwap.CodeOperands
open CodeRegisters (Bank Expr Algebra eval interpret prepare symbolic)
open CodeImage (File)
open CodePassage (previous)

structure Shape where
  key : Nat
  schema : Nat
  binding : Nat
  inputs : Nat
  offset : Nat
  outputs : Nat

def sizes (x : Shape) := if x.inputs = 0 then [] else [8 * x.inputs]

variable {α : Type}

def src (a : Algebra α) (x : Shape) :=
  a.load (a.unpack (a.literal x.schema) (a.read (a.literal x.key))) 8

def args (a : Algebra α) (x : Shape) :=
  if x.inputs = 0 then a.number 0 else a.allocate (a.number (8 * x.inputs))

def dest (a : Algebra α) (x : Shape) := a.add a.frame (a.number x.offset)

def Stores (a : Algebra α) (x : Shape) :=
  (List.range x.inputs).map fun i => (args a x,8*i)

def Matches (a : Algebra α) (x : Shape) (s : Bank α) :=
  s.reg 10 = src a x ∧ s.reg 11 = a.literal x.binding ∧
  s.reg 12 = args a x ∧ s.reg 13 = a.number x.inputs ∧
  s.reg 14 = dest a x ∧ s.reg 15 = a.number x.outputs ∧
  s.alloc = (sizes x).map a.number ∧ s.stores.map (fun w => (w.base,w.offset)) = Stores a x

instance (x : Shape) (s : Bank Expr) : Decidable (Matches symbolic x s) := by
  unfold Matches; infer_instance

def check (f : File) (pc n : Nat) (x : Shape) :=
  x.offset % 8 == 0 && x.outputs > 0 &&
    (prepare f symbolic pc n).any (fun s => decide (Matches symbolic x s))

variable {x : Shape} {s : Bank Expr} {f : File} {pc n : Nat}

theorem evalArgs (a : Algebra α) (x : Shape) : eval a (args symbolic x) = args a x := by
  unfold args
  split <;> rfl

theorem consistent (a : Algebra α) (h : Matches symbolic x s) :
    Matches a x (interpret a s) := by
  obtain ⟨a10,a11,a12,a13,a14,a15,size,slots⟩ := h
  simp only [Matches,interpret,a10,a11,a12,a13,a14,a15,evalArgs,size]
  refine ⟨rfl,rfl,trivial,rfl,rfl,rfl,?_,?_⟩
  · rw [List.map_map]
    rfl
  · have eq := congrArg (List.map fun p : Expr × Nat => (eval a p.1,p.2)) slots
    simpa only [Stores,List.map_map,Function.comp_def,evalArgs] using eq

theorem derived (ok : check f pc n x = true) (a : Algebra α) :
    x.offset % 8 = 0 ∧ 0 < x.outputs ∧
    ∃ b, prepare f a pc n = some b ∧ Matches a x b := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  cases h : prepare f symbolic pc n with
  | none => simp [h] at ok
  | some bank =>
    have m : Matches symbolic x bank := by simpa [h] using ok.2
    exact ⟨ok.1.1,ok.1.2,_,CodeRegisters.prepared a h,consistent a m⟩

def Ready (f : File) (pc n : Nat) (x : Shape) :=
  x.offset % 8 = 0 ∧ 0 < x.outputs ∧
  ∀ (α : Type) (a : Algebra α), ∃ b, CodeRegisters.run f a (CodeRegisters.openBank a)
    (previous pc n).reverse = some b ∧ Matches a x b

theorem ready (ok : check f pc n x = true) : Ready f pc n x :=
  ⟨(derived ok symbolic).1,(derived ok symbolic).2.1,fun _ a => (derived ok a).2.2⟩

end SoraSwap.CodeOperands
