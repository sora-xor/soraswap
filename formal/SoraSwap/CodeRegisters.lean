/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBinding
import SoraSwap.CodePassage

/-!
Track the operands of the straight-line code that prepares a nested
call. Unknown incoming values stay symbolic. Loads read the fixed
source tables. The fresh heap is a write destination. Keep the store
log in order, including stored values. The interpretation lemma allows
arbitrary values for the incoming registers and primitive functions.
-/
namespace SoraSwap.CodeRegisters
open CodeImage (File text)
open CodeFlow (fetch)
open CodePassage (previous)

inductive Expr where
  | external (r : Nat)
  | number (n : Nat)
  | frame
  | literal (index : Nat)
  | add (x y : Expr)
  | load (base : Expr) (offset : Nat)
  | read (key : Expr)
  | unpack (schema data : Expr)
  | allocate (size : Expr)
  deriving DecidableEq

structure Algebra (α : Type) where
  external : Nat → α
  number : Nat → α
  frame : α
  literal : Nat → α
  add : α → α → α
  load : α → Nat → α
  read : α → α
  unpack : α → α → α
  allocate : α → α

def symbolic : Algebra Expr :=
  ⟨.external,.number,.frame,.literal,.add,.load,.read,.unpack,.allocate⟩

variable {α : Type}

def eval (a : Algebra α) : Expr → α
  | .external i => a.external i
  | .number n => a.number n
  | .frame => a.frame
  | .literal n => a.literal n
  | .add x y => a.add (eval a x) (eval a y)
  | .load b i => a.load (eval a b) i
  | .read k => a.read (eval a k)
  | .unpack s d => a.unpack (eval a s) (eval a d)
  | .allocate n => a.allocate (eval a n)

structure Store (α : Type) where
  base : α
  offset : Nat
  value : α

structure Bank (α : Type) where
  reg : Nat → α
  alloc : List α
  stores : List (Store α)

def openBank (a : Algebra α) : Bank α :=
  ⟨fun r => if r = 0 then a.number 0 else if r = 31 then a.frame else a.external r,[],[]⟩

def set (s : Bank α) (r : Nat) (v : α) : Bank α :=
  {s with reg := fun i => if i = r then v else s.reg i}

def interpret (a : Algebra α) (s : Bank Expr) : Bank α :=
  ⟨fun i => eval a (s.reg i),s.alloc.map (eval a),
    s.stores.map fun w => ⟨eval a w.base,w.offset,eval a w.value⟩⟩

inductive Action where
  | copy (dst src : Nat)
  | integer (dst value : Nat)
  | literal (dst index : Nat)
  | add (dst x y : Nat)
  | plus (dst x offset : Nat)
  | load (dst base offset : Nat)
  | store (base value offset : Nat)
  | read
  | unpack
  | allocate
  deriving DecidableEq

/-- The supported ADDI, LOAD64 and STORE64 forms use nonnegative
    offsets. The setup does not change the frame pointer. -/
def action (f : File) (pc : Nat) : Option Action := do
  let w := fetch (text f) pc
  let tag := w >>> 24
  let d := (w >>> 16) % 256
  let x := (w >>> 8) % 256
  let y := w % 256
  if w == 0x60000050 then return .read
  if w == 0x62010036 then return .unpack
  if w == 0x600000f0 then return .allocate
  if tag == 0x31 && y < 128 then return .store d x y
  guard (0 < d ∧ d < 31)
  if tag == 0x34 then return .literal d (w % 65536)
  if tag == 0x35 then return .integer d (← CodeBinding.scalar f (w % 65536))
  if tag == 1 then return .add d x y
  if tag == 0x30 && y < 128 then return .load d x y
  guard (tag == 0x20 && y < 128)
  if x == 0 then return .integer d y
  if y == 0 then return .copy d x
  return .plus d x y

def apply (a : Algebra α) (s : Bank α) : Action → Bank α
  | .copy d i => set s d (s.reg i)
  | .integer d n => set s d (a.number n)
  | .literal d i => set s d (a.literal i)
  | .add d x y => set s d (a.add (s.reg x) (s.reg y))
  | .plus d x n => set s d (a.add (s.reg x) (a.number n))
  | .load d x n => set s d (a.load (s.reg x) n)
  | .store b v n => {s with stores := s.stores ++ [⟨s.reg b,n,s.reg v⟩]}
  | .read => set s 10 (a.read (s.reg 10))
  | .unpack => set s 10 (a.unpack (s.reg 10) (s.reg 11))
  | .allocate => set {s with alloc := s.alloc ++ [s.reg 10]} 10 (a.allocate (s.reg 10))

def run (f : File) (a : Algebra α) (s : Bank α) : List Nat → Option (Bank α)
  | [] => some s
  | pc :: rest => do
      let op ← action f pc
      run f a (apply a s op) rest

def prepare (f : File) (a : Algebra α) (pc count : Nat) :=
  run f a (openBank a) (previous pc count).reverse

theorem initial (a : Algebra α) : interpret a (openBank symbolic) = openBank a := by
  simp only [interpret,openBank,Bank.mk.injEq,List.map_nil,and_true]
  funext i
  split <;> first | rfl | split <;> rfl

theorem assignment (a : Algebra α) (s : Bank Expr) (r : Nat) (x : Expr) :
    interpret a (set s r x) = set (interpret a s) r (eval a x) := by
  simp only [set,interpret,Bank.mk.injEq,and_true]
  funext i
  split <;> rfl

theorem commute (a : Algebra α) (s : Bank Expr) (op : Action) :
    interpret a (apply symbolic s op) = apply a (interpret a s) op := by
  cases op <;> simp only [apply,assignment] <;> first | rfl | simp [set,interpret,symbolic,eval]

theorem simulation (f : File) (a : Algebra α) (s : Bank Expr) (pcs : List Nat) :
    (run f symbolic s pcs).map (interpret a) = run f a (interpret a s) pcs := by
  induction pcs generalizing s with
  | nil => rfl
  | cons i rest ih =>
    rw [run,run]
    cases h : action f i with
    | none => rfl
    | some op => simp only [Option.bind_eq_bind,Option.bind_some,ih,commute]

theorem prepared {f : File} {s : Bank Expr} {pc n : Nat} (a : Algebra α)
    (ok : prepare f symbolic pc n = some s) : prepare f a pc n = some (interpret a s) := by
  unfold prepare at *
  rw [← initial a,← simulation,ok]
  rfl

end SoraSwap.CodeRegisters
