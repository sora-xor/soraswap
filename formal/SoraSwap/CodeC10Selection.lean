/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSelection
import SoraSwap.CodeC10Literals

/-! C10 data flow before the first publication. The algebra represents
successful reads of registers, loads, account identities, typed storage
and literals. The decoder excludes stores, branches and all other services. -/
namespace SoraSwap.CodeC10Selection
open CodeC10Image (File text)
open CodeC10Control (instruction project)
open CodeC10Literals (Within kind)
open CodeSelection (Expr Algebra Action eval symbolic initial apply commute interval)
open CodePassage (previous)

variable {α : Type} {a : Algebra α} {f : File} {pc n : Nat}

def select (f : File) : CodeC10Word.Inst → Option Action
  | .syscall 0x50 => some .read
  | .syscall 0x10036 => some .unpack
  | .syscall 0xa4 => some .authority
  | .syscall 0x10027 => some .subject
  | .literal 0x34 d i =>
    if Within f i ∧ kind f i = 0 then some (.literal d i) else none
  | .immediate 0x30 d x y =>
    if 0 ≤ y then some (.load d x y.toNat) else none
  | .immediate 0x20 d x 0 => some (.copy d x)
  | _ => none

def action (f : File) (pc : Nat) : Option Action := do
  let ins ← CodeC10Word.decode (CodeFlow.fetch (text f) pc)
  let op ← select f ins
  guard (0 < op.dst ∧ op.dst < 31)
  return op

def run (f : File) (a : Algebra α) (r : Nat → α) : List Nat → Option (Nat → α)
  | [] => some r
  | i :: rest => do
    let op ← action f i
    run f a (apply a r op) rest

def prepare (f : File) (a : Algebra α) (stop count : Nat) :=
  if count ≤ stop ∧ stop ≤ (text f).size then
    run f a (initial a) (previous stop count).reverse
  else none

theorem simulation (a : Algebra α) (r : Nat → Expr) (pcs : List Nat) :
    (run f symbolic r pcs).map (fun b i => eval a (b i)) =
      run f a (fun i => eval a (r i)) pcs := by
  induction pcs generalizing r with
  | nil => rfl
  | cons i rest ih =>
    rw [run,run]
    cases h : action f i with
    | none => rfl
    | some op => simp only [Option.bind_eq_bind,Option.bind_some,ih,commute]

theorem prepared {b : Nat → Expr} (a : Algebra α)
    (h : prepare f symbolic pc n = some b) :
    prepare f a pc n = some (fun i => eval a (b i)) := by
  have beginEq : (fun i => eval a (initial symbolic i)) = initial a := by
    funext i
    unfold initial
    split <;> first | rfl | split <;> rfl
  unfold prepare at *
  split at h
  · rename_i bounds
    rw [ite_eq_left bounds,← beginEq,← simulation,h]
    rfl
  · contradiction

def Allowed (f : File) (pc : Nat) :=
  instruction (text f) pc = .next ∨
    ∃ id ∈ [0x50,0x10036,0xa4,0x10027], instruction (text f) pc = .host id

theorem admitted {op : Action} (h : action f pc = some op) :
    (0 < op.dst ∧ op.dst < 31) ∧ Allowed f pc ∧
    ∀ d i, op = .literal d i → Within f i ∧ kind f i = 0 := by
  simp only [action,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,guard] at h
  obtain ⟨ins,read,b,selected,t,ok,rfl⟩ := h
  split at ok
  · rename_i bounds
    refine ⟨bounds,?_⟩
    unfold Allowed instruction CodeC10Control.control
    rw [read]
    unfold select at selected
    split at selected
    all_goals try split at selected
    all_goals try contradiction
    all_goals cases selected
    all_goals simp_all [project]
  · contradiction

theorem unchanged {r b : Nat → α} {pcs : List Nat}
    (h : run f a r pcs = some b) :
    b 0 = r 0 ∧ b 31 = r 31 ∧ ∀ i ∈ pcs, ∃ op, action f i = some op := by
  induction pcs generalizing r with
  | nil =>
    rw [run,Option.some.injEq] at h
    simp [h]
  | cons i rest ih =>
    rw [run] at h
    cases act : action f i with
    | none => simp [act] at h
    | some op =>
      rw [act,Option.bind_eq_bind,Option.bind_some] at h
      obtain ⟨zero,frame,checked⟩ := ih h
      have dst := (admitted act).1
      simp only [apply,ite_eq_right (show 0 ≠ op.dst by omega),
        ite_eq_right (show 31 ≠ op.dst by omega)] at zero frame
      refine ⟨zero,frame,?_⟩
      intro j mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨op,act⟩
      · exact checked _ tail

structure Audited (f : File) (a : Algebra α) (pc n : Nat) (b : Nat → α) : Prop where
  bounds : n ≤ pc ∧ pc ≤ (text f).size
  zero : b 0 = a.zero
  frame : b 31 = a.frame
  span : ∀ i, pc-n ≤ i → i < pc → Allowed f i ∧ ∃ op, action f i = some op

theorem audited {b : Nat → α} (h : prepare f a pc n = some b) : Audited f a pc n b := by
  unfold prepare at h
  split at h
  · rename_i limits
    obtain ⟨zero,frame,checked⟩ := unchanged h
    refine ⟨limits,zero,frame,?_⟩
    intro i lo hi
    obtain ⟨op,act⟩ := checked i (List.mem_reverse.mpr ((interval limits.1).mpr ⟨lo,hi⟩))
    exact ⟨(admitted act).2.1,op,act⟩
  · contradiction

end SoraSwap.CodeC10Selection
