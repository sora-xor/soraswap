/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xCaller

/-!
Check the decoded instructions that transfer the N3x quote arguments
and results. These lists also drive the word machine. Offsets count
bytes, while the control and call targets count four-byte instructions.
-/
namespace SoraSwap.CodeC10N3xABI
open CodeC10Image (File text)
open CodeC10Word (decode Inst)
open CodeC10Control (instruction)
open CodeC10Policy (Loaded)
open CodeC10N3xAmounts (callPC target copied frameSize inputsReady writesBegin retPC last)
open CodeQuoteCalls (Order)
open CodeFlow (fetch)

inductive Op where
  | add (dst base : Nat) (delta : Int)
  | load (dst base offset : Nat)
  | store (src base offset : Nat)
  | imm (dst value : Nat)
  deriving DecidableEq

def read (f : File) (pc : Nat) := decode (fetch (text f) pc)

def simple (f : File) (pc : Nat) : Option Op := do
  match ← read f pc with
  | .immediate 0x20 d s n => some (.add d s n)
  | .immediate 0x30 d s (.ofNat n) => some (.load d s n)
  | .store v s (.ofNat n) => some (.store v s n)
  | .literal 0x35 d k => (CodeC10Literals.scalar f k).map (.imm d)
  | _ => none

def window (f : File) (lo hi : Nat) :=
  (List.range' lo (hi-lo)).mapM (simple f)

def beginPC : Order → Nat
  | .burn => 258
  | .mint => 882

def setup : Order → List Op
  | .burn => [.load 27 31 24,.store 27 31 128,.add 10 31 128,.imm 11 1,.add 12 31 136,.imm 13 6]
  | .mint => [.store 24 31 160,.store 23 31 168,.store 9 31 176,
      .add 10 31 160,.imm 11 3,.add 12 31 184,.imm 13 4]

def saved : Order → Nat
  | .burn => 24
  | .mint => 88

def regs := [2,3,4,5,6,7,8,9,23,24]

def save (o : Order) :=
  regs.zipIdx.map fun e => Op.store e.1 31 (saved o + 8*e.2)

def restore (o : Order) :=
  regs.zipIdx.map fun e => Op.load e.1 31 (saved o + 8*e.2)

def prologue (o : Order) : List Op :=
  [.add 31 31 (-(frameSize o : Int)),.store 1 31 0,.store 12 31 16] ++ save o ++
  [.add 27 10 0,.load 24 27 0] ++ match o with
  | .burn => []
  | .mint => [.load 23 27 8,.load 9 27 16]

def write : Order → List Op
  | .burn => [.store 7 29 0,.store 5 29 8,.store 22 29 16,
      .store 6 29 24,.store 4 29 32,.store 20 29 40]
  | .mint => [.store 18 29 0,.load 27 31 24,.store 27 29 8,
      .load 27 31 32,.store 27 29 16,.load 27 31 40,.store 27 29 24]

def epilogue (o : Order) : List Op :=
  [.load 29 31 16] ++ write o ++ [.add 10 29 0,.imm 11 o.size] ++ restore o ++
    [.load 1 31 0,.add 31 31 (frameSize o)]

def copy : Order → List Op
  | .burn => [.load 9 31 136,.load 8 31 144,.load 7 31 152,
      .load 6 31 160,.load 5 31 168,.load 4 31 176]
  | .mint => [.load 29 31 184,.store 29 31 24,.load 29 31 192,.store 29 31 32,
      .load 29 31 200,.store 29 31 40,.load 29 31 208,.store 29 31 48]

def windows (f : File) (o : Order) :=
  window f (beginPC o) (callPC o) = some (setup o) ∧
  read f (callPC o) = some (.jal 1 ((target o : Int) - callPC o)) ∧
  window f (target o) (inputsReady o) = some (prologue o) ∧
  window f (writesBegin o) (retPC o) = some (epilogue o) ∧
  read f (retPC o) = some (.immediate 0x48 0 1 0) ∧
  window f (callPC o + 1) (copied o) = some (copy o)

instance (f : File) (o : Order) : Decidable (windows f o) := by
  unfold windows
  infer_instance

/-- Ordinary stores in the body may use only the local variables and
outgoing call area. The bottom 24 bytes and all ten saved registers
are protected, even when the mint branch runs past the return. -/
def allowed (o : Order) (off : Nat) :=
  off % 8 = 0 ∧ 24 ≤ off ∧ off + 8 ≤ frameSize o ∧
    (off + 8 ≤ saved o ∨ saved o + 80 ≤ off)

instance (o : Order) (off : Nat) : Decidable (allowed o off) := by
  unfold allowed
  infer_instance

def storeOK (o : Order) : Option Inst → Bool
  | some (.store _ 31 (.ofNat off)) => decide (allowed o off)
  | some (.store ..) | none => false
  | _ => true

def body (o : Order) (i : Nat) :=
  (inputsReady o ≤ i && i < writesBegin o) || (retPC o < i && i ≤ last o) || (57 ≤ i && i ≤ 62)

def call (f : File) (i : Nat) :=
  match instruction (text f) i with
  | .call _ => true
  | _ => false

/-- The two instructions before a nested call set its output pointer
and size. Check every incoming edge to both points. -/
def edge (f : File) (o : Order) (i j : Nat) :=
  (body o j || j == writesBegin o) &&
    (!call f (j+1) || simple f i == some (.add 12 31 (frameSize o - 16 : Nat))) &&
    (!call f j || (j == i+1 && (simple f i == some (.imm 13 1) || simple f i == some (.imm 13 2))))

def row (f : File) (o : Order) (i : Nat) :=
  !body o i || (!CodeC10Authority.changes (fetch (text f) i) 31 && storeOK o (read f i) &&
    (CodeC10Authority.next (text f) i).all fun j => edge f o i j)

def checkOrder (f : File) (o : Order) :=
  decide (windows f o) && !call f (inputsReady o) && !call f (inputsReady o + 1) &&
    (List.range (last o+1)).all (row f o)

def check (f : File) := checkOrder f .burn && checkOrder f .mint

structure Checked (f : File) (o : Order) : Prop where
  blocks : windows f o
  entry : call f (inputsReady o) = false ∧ call f (inputsReady o+1) = false
  protections : ∀ i, body o i = true →
    CodeC10Authority.changes (fetch (text f) i) 31 = false ∧ storeOK o (read f i) = true ∧
    ∀ j ∈ CodeC10Authority.next (text f) i, edge f o i j = true

theorem checked {f : File} (good : check f = true) (o : Order) : Checked f o := by
  have ok : checkOrder f o = true := by
    rw [check,Bool.and_eq_true] at good
    cases o
    · exact good.1
    · exact good.2
  simp only [checkOrder,decide_eq_true_eq,Bool.and_eq_true,Bool.not_eq_true',
    List.all_eq_true,List.mem_range] at ok
  refine ⟨ok.1.1.1,⟨ok.1.1.2,ok.1.2⟩,fun i h => ?_⟩
  have bound : i < last o+1 := by
    have lt : writesBegin o ≤ last o ∧ 62 ≤ last o := by cases o <;> decide
    simp [body] at h
    omega
  simpa [row,h,List.all_eq_true,and_assoc] using ok.2 i bound

structure Certified (x : Loaded) : Prop extends CodeC10N3xCaller.Certified x where
  abi : ∀ o, Checked x.file o

def Covered (files : List Loaded) :=
  ∃ x ∈ files, x.file.owner = CodeRecipes.hub ∧ Certified x

def scan (x : Loaded) := x.file.owner != CodeRecipes.hub || check x.file

theorem covered {files : List Loaded} (previous : CodeC10N3xCaller.Covered files)
    (good : files.all scan = true) : Covered files := by
  obtain ⟨x,mem,owner,ok⟩ := previous
  exact ⟨x,mem,owner,ok,checked (by simpa [scan,owner] using List.all_eq_true.mp good x mem)⟩

end SoraSwap.CodeC10N3xABI
