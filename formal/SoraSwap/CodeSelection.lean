/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBinding
import SoraSwap.CodePassage

/-!
Model the straight-line selection of principal operands before publication.
Initial words and all read primitives are interpreted by the caller. The
model describes successful reads. It does not assume which accounts those
words denote, nor that pointer loads or storage decoding will succeed.
-/
namespace SoraSwap.CodeSelection
open CodeImage (File text)
open CodeFlow (fetch instruction)
open CodeBinding (Within kind)
open CodePassage (previous)

inductive Expr where
  | reg (i : Nat)
  | frame
  | zero
  | literal (i : Nat)
  | load (x : Expr) (offset : Nat)
  | read (key : Expr)
  | unpack (schema data : Expr)
  | authority
  | subject
  deriving DecidableEq

structure Algebra (α : Type) where
  reg : Nat → α
  frame : α
  zero : α
  literal : Nat → α
  load : α → Nat → α
  read : α → α
  unpack : α → α → α
  authority : α
  subject : α

def symbolic : Algebra Expr :=
  ⟨.reg,.frame,.zero,.literal,.load,.read,.unpack,.authority,.subject⟩

variable {α : Type} {a : Algebra α} {f : File} {pc n : Nat}

def eval (a : Algebra α) : Expr → α
  | .reg i => a.reg i
  | .frame => a.frame
  | .zero => a.zero
  | .literal i => a.literal i
  | .load base off => a.load (eval a base) off
  | .read key => a.read (eval a key)
  | .unpack schema data => a.unpack (eval a schema) (eval a data)
  | .authority => a.authority
  | .subject => a.subject

inductive Action where
  | copy (dst src : Nat)
  | load (dst base offset : Nat)
  | literal (dst index : Nat)
  | read
  | unpack
  | authority
  | subject
  deriving DecidableEq

def Action.dst : Action → Nat
  | .copy d _ | .load d _ _ | .literal d _ => d
  | .read | .unpack | .authority | .subject => 10

/-- Literal indices use the full 16-bit operand. Loads admit only
    nonnegative signed byte offsets. ADDI is restricted to copies. -/
def action (f : File) (pc : Nat) : Option Action :=
  let w := fetch (text f) pc
  let op := w >>> 24
  let d := (w >>> 16) % 256
  let x := (w >>> 8) % 256
  let y := w % 256
  let i := w % 65536
  if w = 0x60000050 then some .read
  else if w = 0x62010036 then some .unpack
  else if w = 0x600000a4 then some .authority
  else if w = 0x62010027 then some .subject
  else if 0 < d ∧ d < 31 then
    if op = 0x34 then
      if Within f i ∧ kind f i = 0 then some (.literal d i) else none
    else if x < 32 ∧ op = 0x30 ∧ y < 128 then some (.load d x y)
    else if x < 32 ∧ op = 0x20 ∧ y = 0 then some (.copy d x)
    else none
  else none

def initial (a : Algebra α) (i : Nat) :=
  if i = 0 then a.zero else if i = 31 then a.frame else a.reg i

def result (a : Algebra α) (r : Nat → α) : Action → α
  | .copy _ i => r i
  | .load _ i off => a.load (r i) off
  | .literal _ i => a.literal i
  | .read => a.read (r 10)
  | .unpack => a.unpack (r 10) (r 11)
  | .authority => a.authority
  | .subject => a.subject

def apply (a : Algebra α) (r : Nat → α) (op : Action) (i : Nat) :=
  if i = op.dst then result a r op else r i

def run (f : File) (a : Algebra α) (r : Nat → α) : List Nat → Option (Nat → α)
  | [] => some r
  | i :: rest => do
    let op ← action f i
    run f a (apply a r op) rest

def prepare (f : File) (a : Algebra α) (stop count : Nat) :=
  if count ≤ stop ∧ stop ≤ (text f).size then
    run f a (initial a) (previous stop count).reverse
  else none

theorem commute (a : Algebra α) (r : Nat → Expr) (op : Action) :
    (fun i => eval a (apply symbolic r op i)) = apply a (fun i => eval a (r i)) op := by
  funext i
  unfold apply
  split
  · cases op <;> rfl
  · rfl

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

/-- The exact four host words, or one of the three register opcodes.
    STORE64, allocation, publication and control transfers are excluded. -/
def Allowed (f : File) (pc : Nat) :=
  let w := fetch (text f) pc
  w ∈ [0x60000050,0x62010036,0x600000a4,0x62010027] ∨
    w >>> 24 ∈ [0x34,0x30,0x20]

theorem admitted {op : Action} (h : action f pc = some op) :
    (0 < op.dst ∧ op.dst < 31) ∧ Allowed f pc ∧
    ∀ d i, op = .literal d i → Within f i ∧ kind f i = 0 := by
  unfold action at h
  dsimp only at h
  repeat' first | split at h | contradiction
  all_goals cases h
  all_goals simp_all [Action.dst,Allowed]

theorem effects (h : Allowed f pc) :
    instruction (text f) pc = .next ∨
      ∃ id ∈ [0x50,0x10036,0xa4,0x10027], instruction (text f) pc = .host id := by
  simp only [Allowed,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (r | r | r | r) | (r | r | r)
  · exact .inr ⟨0x50,by decide,by rw [instruction,r]; rfl⟩
  · exact .inr ⟨0x10036,by decide,by rw [instruction,r]; rfl⟩
  · exact .inr ⟨0xa4,by decide,by rw [instruction,r]; rfl⟩
  · exact .inr ⟨0x10027,by decide,by rw [instruction,r]; rfl⟩
  all_goals exact .inl (by simp [instruction,CodeFlow.decode,r])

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

theorem interval {i : Nat} (small : n ≤ pc) :
    i ∈ previous pc n ↔ pc-n ≤ i ∧ i < pc := by
  induction n generalizing pc with
  | zero => simp [previous]
  | succ k ih =>
    rw [previous,List.mem_cons,ih (by omega)]
    omega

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

end SoraSwap.CodeSelection
