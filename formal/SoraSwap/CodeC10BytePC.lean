/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Image

/-! Addresses in IVM memory exclude the 48-byte header, but include the
directory. The prepared table starts at the first instruction. -/
namespace SoraSwap.CodeC10BytePC
open CodeC10Image (File Root text header Certified layout)

abbrev Word := BitVec 64

def base (f : File) := f.offset - 48
def address (f : File) (i : Nat) := BitVec.ofNat 64 (base f + i * 4)
def sentinel (f : File) := BitVec.ofNat 64 (f.size - 48)
def residue (f : File) := BitVec.ofNat 64 (base f % 4)
def index (f : File) (pc : Word) : Option Nat :=
  let k := pc.toNat - base f
  if base f ≤ pc.toNat ∧ pc.toNat < f.size - 48 ∧ k % 4 = 0 then some (k / 4)
  else none

def relative (pc : Word) (delta : Int) := pc + BitVec.ofInt 64 (delta * 4)
def align (f : File) (link : Word) := ((link - residue f) &&& (~~~3)) ||| residue f

structure Fits (f : File) : Prop where
  start : 48 ≤ f.offset
  length : f.size = f.offset + (text f).size * 4
  limit : f.size ≤ 48 + 1048576

variable {f : File} {rs : List Root} {i j : Nat} {pc : Word}

theorem fits (ok : Certified f rs) : Fits f := by
  have ready := ok.valid
  simp only [layout,Bool.and_eq_true,beq_iff_eq] at ready
  have extent := CodeC10Header.extent ready.1.2
  have minimum : 96 ≤ f.offset := (CodeC10Header.integrity extent.1).1
  exact ⟨by omega,ready.1.1.2,extent.2.2.1⟩

theorem exactPC (ok : Fits f) (live : i ≤ (text f).size) :
    (address f i).toNat = base f + i * 4 ∧ base f + i * 4 ≤ 1048576 := by
  have bound := ok.limit
  have start := ok.start
  have len := ok.length
  unfold address base
  rw [BitVec.toNat_ofNat]
  omega

theorem endPC (ok : Fits f) : sentinel f = address f (text f).size := by
  have start := ok.start
  have len := ok.length
  unfold sentinel address base
  congr 1
  omega

theorem below (ok : Fits f) (live : i < (text f).size) :
    address f i ≠ sentinel f := by
  rw [endPC ok]
  intro same
  have eq := congrArg BitVec.toNat same
  rw [(exactPC ok (Nat.le_of_lt live)).1,(exactPC ok (Nat.le_refl _)).1] at eq
  omega

theorem lookup (ok : Fits f) : index f pc = some i ↔
    i < (text f).size ∧ pc = address f i := by
  have bound := ok.limit
  have start := ok.start
  have len := ok.length
  have b : base f = f.offset - 48 := rfl
  constructor
  · simp only [index]
    split
    · intro eq
      have eq' := Option.some.inj eq
      have live : i < (text f).size := by omega
      refine ⟨live,BitVec.eq_of_toNat_eq ?_⟩
      rw [(exactPC ok (Nat.le_of_lt live)).1]
      omega
    · simp
  · rintro ⟨live,rfl⟩
    simp only [index,(exactPC ok (Nat.le_of_lt live)).1]
    split
    · congr 1
      omega
    · omega

theorem plusFour (f : File) (i : Nat) :
    address f i + 4 = address f (i+1) := by
  unfold address
  rw [show base f + (i+1) * 4 = base f + i * 4 + 4 by omega,BitVec.ofNat_add _ 4]
  rfl

theorem displacement {delta : Int} (eq : (i : Int) + delta = j) :
    relative (address f i) delta = address f j := by
  have offset : ((base f + i * 4 : Nat) : Int) + delta * 4 = ((base f + j * 4 : Nat) : Int) := by
    omega
  simpa only [relative,address,BitVec.ofInt_add,BitVec.ofInt_natCast] using congrArg (BitVec.ofInt 64) offset

theorem clear (v : Word) : (v &&& (~~~3)).toNat = 4 * (v.toNat / 4) := by
  have split : (v &&& 3) + (v &&& (~~~3)) = v := by
    rw [BitVec.add_eq_or_of_and_eq_zero,← BitVec.and_or_distrib_left,BitVec.or_not_self]
    · exact BitVec.and_allOnes
    · rw [BitVec.and_assoc,← BitVec.and_assoc (3 : Word),BitVec.and_comm (3 : Word),
        BitVec.and_assoc v 3,BitVec.and_not_self]
      simp
  have eq : v &&& (~~~3) = v - (v &&& 3) := by
    rw [eq_comm,BitVec.sub_eq_iff_eq_add,BitVec.add_comm]
    exact split.symm
  rw [eq,BitVec.toNat_sub,BitVec.toNat_and]
  change (2^64 - (v.toNat &&& 2^2 - 1) + v.toNat) % 2^64 = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have h := v.isLt
  omega

theorem masked (f : File) (v : Word) :
    (align f v).toNat = 4 * ((v - residue f).toNat / 4) + base f % 4 := by
  rw [align,BitVec.toNat_or,clear]
  have r : (residue f).toNat = base f % 4 := by
    rw [residue,BitVec.toNat_ofNat]
    omega
  rw [r]
  exact (Nat.two_pow_add_eq_or_of_lt (i := 2) (by omega) _).symm

/-- The accepted values form one four-byte interval starting at the expected
address, even when the first instruction is not aligned to an absolute multiple of four. -/
theorem accepts (ok : Fits f) (live : i ≤ (text f).size) :
    align f pc = address f i ↔ base f + i * 4 ≤ pc.toNat ∧ pc.toNat < base f + i * 4 + 4 := by
  have h := pc.isLt
  have lim := (exactPC ok live).2
  have r : (residue f).toNat = base f % 4 := by
    rw [residue,BitVec.toNat_ofNat]
    omega
  rw [← BitVec.toNat_inj,masked,BitVec.toNat_sub,r,(exactPC ok live).1]
  omega

end SoraSwap.CodeC10BytePC
