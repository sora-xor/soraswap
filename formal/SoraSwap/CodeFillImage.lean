/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFillBlocks
import SoraSwap.CodeRouteRecord

/-!
Tie the posting and fee interpreters to one compiled pool. Check the
getter and fee entry signatures, literal directory, map key types,
reserve paths and the two-field fee table schema.
-/
namespace SoraSwap.CodeFillImage
open CodeImage (File text)
open CodeFillBlocks (slice capture expected)
open CodePoolABI (typed)
open CodeC10Literals (callable literal contents scalar numeric)

structure Fees where
  shares : List Nat
  credit : List Nat
  base : List Nat
  quoteSide : List Nat
  deriving DecidableEq

def read (f : File) : Fees :=
  ⟨slice f 1644 55,slice f 2304 134,slice f 3052 62,slice f 3114 62⟩

def helpers : Fees :=
  ⟨FillCredit.supplyCode,FillCredit.creditCode,FillCredit.baseGetter,FillCredit.quoteGetter⟩

def Fees.program (a : Fees) (pc : Nat) :=
  if pc < 1644 then none else if pc < 1699 then a.shares[pc-1644]?
  else if pc < 2304 then none else if pc < 2438 then a.credit[pc-2304]?
  else if pc < 3052 then none else if pc < 3114 then a.base[pc-3052]?
  else a.quoteSide[pc-3114]?

def signatures (f : File) :=
  let pair := [[1,2,0,0,0],[5,2],[5,1]]
  callable f ⟨2304,128,3,1⟩ [[5,0],[5,2],[5,0]] [[6]] &&
    callable f ⟨1644,48,1,1⟩ [[5,0]] [[5,2]] &&
    callable f ⟨3052,48,1,3⟩ [[5,0]] pair && callable f ⟨3114,48,1,3⟩ [[5,0]] pair

def paths : List CodeData.Field :=
  [⟨34,"ActiveBin",none,6,.integer⟩,
   ⟨18,"BinReserveBase",some 6,19,.quantity⟩,
   ⟨20,"BinReserveQuote",some 6,19,.quantity⟩,
   ⟨21,"BinShareSupply",some 6,19,.quantity⟩]

def pots : List (Nat × String) := [(47,"BinFeePotBase"),(49,"BinFeePotQuote")]

def pot (f : File) (i : Nat) (name : String) :=
  StateLayout.Field.mk name (some .integer) .pot ∈ StateLayout.fields f.owner ∧
    CodeC10Literals.mapName f i name

instance (f : File) (i : Nat) (name : String) : Decidable (pot f i name) := by
  unfold pot; infer_instance

def schema (f : File) :=
  literal f 48 0x010900 CodeBinding.schemaTag 0 ∧
    contents f 48 = [13,0,0,0,0,0,0,0,75,83,86,49,3,0,1,2,0,5,2,5,1]

instance (f : File) : Decidable (schema f) := by unfold schema; infer_instance

def offsets : List (Nat × Nat) := [(1,1),(8,3),(13,2)]

def numbers : List (Nat × NumericScalar.Scalar) :=
  [(9,⟨.integer,1,0⟩),(41,⟨.integer,28,0⟩),(37,⟨.quantity,0,0⟩),(63,⟨.decimal,0,0⟩)]

def check (f : File) :=
  decide (6881 ≤ (text f).size ∧ capture f = expected ∧ read f = helpers) &&
    signatures f && paths.all (fun a => decide (typed f a)) &&
    pots.all (fun a => decide (pot f a.1 a.2)) && decide (schema f) &&
    offsets.all (fun a => scalar f a.1 == some a.2) &&
    numbers.all (fun a => decide (numeric f a.1 a.2))

structure Verified (f : File) : Prop where
  size : 6881 ≤ (text f).size
  loop : capture f = expected
  calls : read f = helpers
  abi : signatures f = true
  fields : ∀ a ∈ paths, typed f a
  tables : ∀ a ∈ pots, pot f a.1 a.2
  tuple : schema f
  words : ∀ a ∈ offsets, scalar f a.1 = some a.2
  literals : ∀ a ∈ numbers, numeric f a.1 a.2

theorem verified {f : File} (ok : check f = true) : Verified f := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨a,b,c⟩,d⟩,e⟩,g⟩,h⟩,i⟩,j⟩ := ok
  exact ⟨a,b,c,d,e,g,h,i,j⟩

theorem feeProgram {f : File} (image : Verified f) : (read f).program = FillCredit.program := by
  rw [image.calls]
  rfl

end SoraSwap.CodeFillImage
