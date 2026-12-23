/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ChildSchema

/-! Capture a flat argument tape through the guest's two read ports.
Reading even one inaccessible byte of a pointer rejects the capture.
Public labels and physical ownership are still runtime conditions. -/
namespace SoraSwap.CodeC10ChildCapture
open CodeC10ChildSchema (Spec)
open CodeC10MemoryPort (ReadPort)
open CodeC10BytePC (Word)
open NumericScalar (Scalar Valid Kind)
open NoritoChecksum (Bytes)

structure Tape where
  numbers : List Scalar
  flag : Option Bool
  deriving Repr, DecidableEq

def Tape.rows (t : Tape) := t.numbers.map NumericFrame.envelope
def suffix (b : Option Bool) : List Word := b.toList.map fun v => if v then 1 else 0

def pointer (port : ReadPort) (w : Word) (k : Kind) : Option Scalar := do
  guard (w.toNat ≠ 0)
  let raw ← CodeC10ArgumentBytes.envelope (fun i => (port i).getD 0) w.toNat
  guard (w.toNat + raw.length < 2^64 ∧
    (List.range raw.length).all fun i => (port (w.toNat+i)).isSome)
  let x ← NumericFrame.parse raw
  guard (x.kind = k)
  return x

def collect (port : ReadPort) (read : Nat → Option Word) :
    Nat → List (String × Kind) → Option (List Scalar)
  | _,[] => some []
  | a,(_,k)::tail => do
    let w ← read a
    let x ← pointer port w k
    return x :: (← collect port read (a+8) tail)

def boolean (read : Nat → Option Word) (a : Nat) : Option String → Option (Option Bool)
  | none => some none
  | some _ => do
    let w ← read a
    if w = 0 then return some false
    else if w = 1 then return some true
    else none

def capture (s : Spec) (port : ReadPort) (read : Nat → Option Word) (a : Nat) : Option Tape := do
  guard ((a = 0 ↔ s.width = 0) ∧ a % 8 = 0 ∧ s.width ≤ 8192 ∧
    (s.width ≠ 0 → 0x100000 ≤ a ∧ a + 8*s.width ≤ 0x200000))
  let xs ← collect port read a s.pointers
  let b ← boolean read (a+8*xs.length) s.flag
  return ⟨xs,b⟩

variable {port : ReadPort} {read : Nat → Option Word} {a : Nat} {w : Word} {k : Kind}
  {x : Scalar} {xs : List Scalar} {ps : List (String × Kind)} {s : Spec} {t : Tape}

def Accessible (port : ReadPort) (w : Word) (x : Scalar) :=
  w.toNat ≠ 0 ∧ w.toNat + (NumericFrame.envelope x).length < 2^64 ∧
    ∀ i b, (NumericFrame.envelope x)[i]? = some b → port (w.toNat+i) = some b.toBitVec

theorem captured (ok : pointer port w k = some x) :
    Valid x ∧ x.kind = k ∧ Accessible port w x := by
  simp only [pointer,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,nz,raw,env,_,bound,y,num,_,kind,rfl⟩ := ok
  simp [guard] at nz bound kind
  obtain ⟨valid,rfl⟩ := NumericFrame.exact.mp num
  refine ⟨valid,kind,nz,bound.1,?_⟩
  intro i b hit
  have lt := (List.getElem?_eq_some_iff.mp hit).1
  have accessible := bound.2 i lt
  obtain ⟨byte,readAt⟩ := Option.ne_none_iff_exists'.mp accessible
  have eq := Option.some.inj (hit.symm.trans (CodeC10ArgumentBytes.byteAt env lt))
  simp [readAt] at eq
  rw [readAt,eq]

theorem numbers (ok : collect port read a ps = some xs) :
    xs.map Scalar.kind = ps.map Prod.snd ∧
    (∀ x ∈ xs, Valid x) ∧
    ∀ i x, xs[i]? = some x → ∃ w, read (a+8*i) = some w ∧ Accessible port w x := by
  induction ps generalizing xs a with
  | nil =>
    cases Option.some.inj ok
    simp
  | cons p ps ih =>
    rcases p with ⟨name,k⟩
    simp only [collect,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨w,r,x,get,tail,rest,rfl⟩ := ok
    obtain ⟨valid,kind,access⟩ := captured get
    obtain ⟨order,all,positions⟩ := ih rest
    refine ⟨by simp [order,kind],by simp [valid]; exact all,?_⟩
    intro i y hit
    cases i with
    | zero =>
      cases Option.some.inj hit
      exact ⟨w,by simpa using r,access⟩
    | succ i =>
      rw [show a+8*(i+1) = a+8+8*i by omega]
      exact positions i y hit

theorem last {name : Option String} {flag : Option Bool}
    (ok : boolean read a name = some flag) :
    flag.isSome = name.isSome ∧ ∀ w ∈ suffix flag, read a = some w := by
  cases name with
  | none => cases Option.some.inj ok; simp [suffix]
  | some name =>
    obtain ⟨w,r,rest⟩ := Option.bind_eq_some_iff.mp ok
    split at rest
    · subst w; cases Option.some.inj rest; simp [suffix,r]
    split at rest
    · subst w; cases Option.some.inj rest; simp [suffix,r]
    contradiction

structure Typed (s : Spec) (t : Tape) : Prop where
  kinds : t.numbers.map Scalar.kind = s.pointers.map Prod.snd
  valid : ∀ x ∈ t.numbers, Valid x
  flag : t.flag.isSome = s.flag.isSome

theorem Typed.width (typed : Typed s t) : t.rows.length + (suffix t.flag).length = s.width := by
  have eq := congrArg List.length typed.kinds
  have flag := typed.flag
  simp only [Tape.rows,suffix,Spec.width,List.length_map] at *
  cases a : t.flag <;> cases b : s.flag <;> simp [a,b] at flag ⊢ <;> exact eq

structure Captured (s : Spec) (port : ReadPort) (read : Nat → Option Word)
    (a : Nat) (t : Tape) : Prop extends Typed s t where
  empty : a = 0 ↔ s.width = 0
  aligned : a % 8 = 0
  count : s.width ≤ 8192
  heap : s.width ≠ 0 → 0x100000 ≤ a ∧ a + 8*s.width ≤ 0x200000
  numbers : ∀ i x, t.numbers[i]? = some x →
    ∃ w, read (a+8*i) = some w ∧ Accessible port w x
  inline : ∀ w ∈ suffix t.flag, read (a+8*t.numbers.length) = some w

theorem exact (ok : capture s port read a = some t) : Captured s port read a t := by
  simp only [capture,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,g,xs,get,b,h,rfl⟩ := ok
  simp only [guard] at g
  split at g
  case isFalse => contradiction
  rename_i guards
  obtain ⟨kinds,valid,each⟩ := numbers get
  obtain ⟨flag,tail⟩ := last h
  exact ⟨⟨kinds,valid,flag⟩,guards.1,guards.2.1,guards.2.2.1,guards.2.2.2,each,tail⟩

end SoraSwap.CodeC10ChildCapture
