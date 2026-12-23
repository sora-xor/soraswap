/- SPDX-License-Identifier: Apache-2.0 -/
import Std

/-! Canonical C10 words. Each register is five bits. A STORE names
its value before its base. Branch and jump offsets count instructions.
SCALL carries the entire low 24 bits, including the numeric services. -/
namespace SoraSwap.CodeC10Word

inductive Format where
  | three | two | immediate | rotate | store | branch | jal | offset | syscall | literal | halt
  deriving DecidableEq, Repr

def format (op : Nat) : Option Format :=
  if op = 0x60 then some .syscall
  else if op = 0x20 ∨ op = 0x30 ∨ op = 0x48 ∨ (0x21 ≤ op ∧ op ≤ 0x24) then some .immediate
  else if op = 0x31 then some .store
  else if op = 0x34 ∨ op = 0x35 then some .literal
  else if 0x40 ≤ op ∧ op ≤ 0x45 then some .branch
  else if op = 0x46 then some .jal
  else if op = 0x4a ∨ op = 0x4b then some .offset
  else if op = 0x49 then some .halt
  else if op = 0x25 ∨ op = 0x26 then some .rotate
  else if op = 0x0c ∨ op = 0x0d ∨ (0x1a ≤ op ∧ op ≤ 0x1d) ∨ op = 0x27 then some .two
  else if (1 ≤ op ∧ op ≤ 0x1f) ∨ (0x28 ≤ op ∧ op ≤ 0x2a) then some .three
  else none

def opcode (w : Nat) := w / 16777216
def rd (w : Nat) := w / 524288 % 32
def rs1 (w : Nat) := w / 16384 % 32
def rs2 (w : Nat) := w / 512 % 32

def signed (v modulus : Nat) : Int :=
  if v < modulus / 2 then v else (v : Int) - modulus

def bits (offset : Int) (modulus : Nat) : Nat :=
  if offset < 0 then (offset + modulus).toNat else offset.toNat

inductive Inst where
  | three (op dst lhs rhs : Nat)
  | two (op dst src : Nat)
  | immediate (op dst src : Nat) (value : Int)
  | rotate (op dst src amount : Nat)
  | store (value base : Nat) (displacement : Int)
  | branch (op lhs rhs : Nat) (offset : Int)
  | jal (link : Nat) (offset : Int)
  | jump (link : Bool) (offset : Int)
  | syscall (id : Nat)
  | literal (op dst index : Nat)
  | halt
  deriving DecidableEq, Repr

def unpack (w : Nat) : Format → Inst
  | .three => .three (opcode w) (rd w) (rs1 w) (rs2 w)
  | .two => .two (opcode w) (rd w) (rs1 w)
  | .immediate => .immediate (opcode w) (rd w) (rs1 w) (signed (w % 16384) 16384)
  | .rotate => .rotate (opcode w) (rd w) (rs1 w) (w % 64)
  | .store => .store (rd w) (rs1 w) (signed (w % 16384) 16384)
  | .branch => .branch (opcode w) (rd w) (rs1 w) (signed (w % 16384) 16384)
  | .jal => .jal (rd w) (signed (w % 524288) 524288)
  | .offset => .jump (opcode w == 0x4b) (signed (w % 16777216) 16777216)
  | .syscall => .syscall (w % 16777216)
  | .literal => .literal (opcode w) (rd w) (w % 65536)
  | .halt => .halt

def canonical (w : Nat) : Format → Bool
  | .three => w % 512 == 0
  | .two => w % 16384 == 0
  | .rotate => w % 16384 < 64
  | .literal => w % 524288 < 65536
  | .halt => w % 16777216 == 0
  | _ => true

def decode (w : Nat) : Option Inst := do
  guard (w < 4294967296)
  let f ← format (opcode w)
  guard (canonical w f)
  return unpack w f

def pack (op a b v : Nat) := op * 16777216 + a * 524288 + b * 16384 + v

def encode : Inst → Nat
  | .three op d x y => pack op d x (y * 512)
  | .two op d x => pack op d x 0
  | .immediate op d x k => pack op d x (bits k 16384)
  | .rotate op d x k => pack op d x k
  | .store x base k => pack 0x31 x base (bits k 16384)
  | .branch op x y k => pack op x y (bits k 16384)
  | .jal d k => pack 0x46 d 0 (bits k 524288)
  | .jump link k => pack (if link then 0x4b else 0x4a) 0 0 (bits k 16777216)
  | .syscall id => pack 0x60 0 0 id
  | .literal op d index => pack op d 0 index
  | .halt => 0x49000000

theorem signed_exact {v m : Nat} (h : v < m) :
    bits (signed v m) m = v ∧ -((m+1 : Nat) / 2 : Nat) ≤ signed v m ∧
      signed v m < (m / 2 : Nat) := by
  simp only [signed,bits]
  split <;> split <;> omega

theorem packed (w : Nat) :
    pack (opcode w) (rd w) (rs1 w) (w % 16384) = w := by
  simp only [pack,opcode,rd,rs1]
  omega

theorem accepted {w : Nat} {i : Inst} :
    decode w = some i ↔ w < 4294967296 ∧
      ∃ f, format (opcode w) = some f ∧ canonical w f ∧ i = unpack w f := by
  by_cases hw : w < 4294967296
  · cases hf : format (opcode w) with
    | none => simp [decode,guard,hw,hf]
    | some f =>
      by_cases ok : canonical w f = true
      · simp only [decode,guard,hw,ite_true,hf,Option.bind_eq_bind,Option.bind_some,
          ok,Option.pure_def,Option.some.injEq,true_and,exists_eq_left']
        exact eq_comm
      · simp [decode,guard,hw,hf,ok]
        intro no; cases no
  · simp [decode,guard,hw]
    intro no; cases no

theorem tag {o : Nat} {f : Format} (h : format o = some f) :
    match f with
    | .syscall => o = 0x60
    | .halt => o = 0x49
    | .offset => o = 0x4a ∨ o = 0x4b
    | .jal => o = 0x46
    | .store => o = 0x31
    | _ => True := by
  unfold format at h
  repeat' split at h
  all_goals cases h <;> first | trivial | assumption

theorem packedHigh (w : Nat) :
    pack (opcode w) (rd w) 0 (w % 524288) = w := by
  simp only [pack,opcode,rd]
  omega

set_option maxRecDepth 4096 in
theorem exactWord {w : Nat} {i : Inst} (h : decode w = some i) : encode i = w := by
  obtain ⟨_,f,hf,valid,rfl⟩ := accepted.mp h
  have kind := tag hf
  have full := packed w
  have hi := packedHigh w
  have lo := (signed_exact (Nat.mod_lt w (by decide : 0 < 16384))).1
  have mid := (signed_exact (Nat.mod_lt w (by decide : 0 < 524288))).1
  have far := (signed_exact (Nat.mod_lt w (by decide : 0 < 16777216))).1
  cases f <;> simp only [encode,unpack,lo,mid,far,canonical,beq_iff_eq,decide_eq_true_eq] at valid ⊢
  · have e : rs2 w * 512 = w % 16384 := by unfold rs2; omega
    rw [e]; exact full
  · rw [valid] at full; exact full
  · exact full
  · have e : w % 64 = w % 16384 := by omega
    rw [e]; exact full
  · change opcode w = _ at kind
    rw [← kind]; exact full
  · exact full
  · change opcode w = _ at kind
    rw [← kind]; exact hi
  · change opcode w = 0x4a ∨ opcode w = 0x4b at kind
    unfold pack
    rcases kind with a | a <;> simp [a] <;> unfold opcode at a <;> omega
  · change opcode w = _ at kind
    unfold opcode at kind
    unfold pack
    omega
  · have e : w % 65536 = w % 524288 := by omega
    rw [e]; exact hi
  · change opcode w = _ at kind
    unfold opcode at kind
    omega

theorem injective {x y : Nat} {i : Inst}
    (hx : decode x = some i) (hy : decode y = some i) : x = y :=
  (exactWord hx).symm.trans (exactWord hy)

end SoraSwap.CodeC10Word
