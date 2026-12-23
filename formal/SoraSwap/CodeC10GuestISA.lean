/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Directory

/-! Lower the ordinary instructions in the reviewed images to their
data effects. Branch selection, x1, abort and HALT belong to the
strict control projection, which runs before any effects. -/
namespace SoraSwap.CodeC10GuestISA
open CodeC10Image (File)
open CodeC10BytePC (Word)
open CodeC10ControlStep (Bank read)
open CodeC10Word (Inst)
open CodeC10Literals (Within kind start scalar)
open CodeC10WordMemory (put valid effective deposit)
open CodeC10MemoryPort (ReadPort)
open CodeC10Region (Store)

inductive Alu where
  | add | mul | eq | ne | xor
  deriving DecidableEq, Repr

def calculate : Alu → Word → Word → Word
  | .add,x,y => x + y
  | .mul,x,y => x * y
  | .eq,x,y => if x = y then 1 else 0
  | .ne,x,y => if x ≠ y then 1 else 0
  | .xor,x,y => x ^^^ y

inductive Action where
  | binary (op : Alu) (dst lhs rhs : Nat)
  | immediate (op : Alu) (dst src : Nat) (value : Int)
  | load (dst base : Nat) (disp : Int)
  | store (src base : Nat) (disp : Int)
  | constant (dst : Nat) (value : Word)
  | service (id : Nat)
  | control
  | leave
  deriving DecidableEq, Repr

def lower (f : File) : Inst → Option Action
  | .three 1 d x y => some (.binary .add d x y)
  | .three 0xe d x y => some (.binary .eq d x y)
  | .three 0xf d x y => some (.binary .ne d x y)
  | .three 0x10 d x y => some (.binary .mul d x y)
  | .immediate 0x20 d x k => some (.immediate .add d x k)
  | .immediate 0x23 d x k => some (.immediate .xor d x k)
  | .immediate 0x30 d x k => some (.load d x k)
  | .immediate 0x48 0 1 0 => some .leave
  | .store v b k => some (.store v b k)
  | .literal 0x34 d i =>
    if Within f i ∧ kind f i = 0 ∧ 48 ≤ start f i then
      some (.constant d (BitVec.ofNat 64 (start f i - 48)))
    else none
  | .literal 0x35 d i => (scalar f i).map fun n => .constant d (BitVec.ofNat 64 n)
  | .syscall id => some (.service id)
  | .branch 0x40 .. | .branch 0x41 .. | .branch 0x43 .. | .jal 0 .. | .jal 1 .. | .halt =>
    some .control
  | _ => none

structure Reply where
  regs : List (Nat × Word)
  stores : List Store

/-- The caller fixes the host for the entire execution. It can inspect
the service ordinal, number, register bank and readable bytes only. -/
abbrev Host := Nat → Nat → Bank → ReadPort → Option Reply

def update (b : Bank) (r : Reply) :=
  r.regs.foldl (fun acc change => put acc change.1 change.2) b

def set (d : Nat) (v : Word) : Reply := ⟨[(d,v)],[]⟩

def eval (b : Bank) (ld : Nat → Option Word) (host : Nat → Option Reply) : Action → Option Reply
  | .binary op d x y => some (set d (calculate op (read b x) (read b y)))
  | .immediate op d x k => some (set d (calculate op (read b x) (BitVec.ofInt 64 k)))
  | .load d x k => (ld (effective b x k)).map (set d)
  | .store v x k =>
    if valid (effective b x k) then some ⟨[],[deposit b v x k]⟩ else none
  | .constant d v => some (set d v)
  | .service id => host id
  | .control | .leave => some ⟨[],[]⟩

variable {f : File} {d i : Nat} {a : Action}

theorem pointer (h : lower f (.literal 0x34 d i) = some a) :
    Within f i ∧ kind f i = 0 ∧ 48 ≤ start f i ∧
      a = .constant d (BitVec.ofNat 64 (start f i - 48)) := by
  rw [lower] at h
  split at h <;> simp_all

theorem integer (h : lower f (.literal 0x35 d i) = some a) :
    ∃ n, scalar f i = some n ∧ a = .constant d (BitVec.ofNat 64 n) := by
  rw [lower,Option.map_eq_some_iff] at h
  obtain ⟨n,e,rfl⟩ := h
  exact ⟨n,e,rfl⟩

theorem overwrite (b : Bank) (d i : Nat) (v : Word) :
    read (update b (set d v)) i = if i = 0 then 0 else if i = d then v else read b i := by
  exact CodeC10WordMemory.after b d i v

theorem wrapping (x y : Word) :
    (calculate .add x y).toNat = (x.toNat + y.toNat) % 2^64 ∧
    (calculate .mul x y).toNat = (x.toNat * y.toNat) % 2^64 := by
  simp only [calculate,BitVec.toNat_add,BitVec.toNat_mul,and_self]

theorem comparisons (x y : Word) :
    (calculate .eq x y = 1 ↔ x = y) ∧ (calculate .ne x y = 1 ↔ x ≠ y) := by
  by_cases eq : x = y <;> simp [calculate,eq]

end SoraSwap.CodeC10GuestISA
