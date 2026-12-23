/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePlanBlocks
import SoraSwap.CodePoolInverseTable
import SoraSwap.CodeC10Literals

/-!
Bind every planner block, call target and literal operand to a single
pool file. The existing pool check supplies the error descriptor.
Decimal fields have KSV type 1 and directed indices are signed integers.
-/
namespace SoraSwap.CodePlanImage
open CodeImage (File)
open CodeC10Literals (callable numeric scalar)
open CodePlanBlocks (Bound)

def signatures (f : File) :=
  CodePoolInverse.signatures f &&
    callable f ⟨1,32,1,1⟩ [[5,0]] [[5,0]] &&
    callable f ⟨985,64,2,1⟩ [[5,0],[5,0]] [[5,0]] &&
    callable f ⟨1255,48,1,1⟩ [[5,8]] [[5,0]] &&
    callable f ⟨1300,80,3,1⟩ [[5,2],[5,2],[5,0]] [[5,2]] &&
    callable f ⟨1534,48,1,1⟩ [[5,0]] [[5,2]] &&
    callable f ⟨1589,48,1,1⟩ [[5,0]] [[5,2]] &&
    callable f ⟨3176,48,2,1⟩ [[5,2],[5,0]] [[5,2]]

def paths : List CodeData.Field := [
  ⟨7,"BinPrice",some 6,28,.decimal⟩,
  ⟨18,"BinReserveBase",some 6,19,.quantity⟩,
  ⟨20,"BinReserveQuote",some 6,19,.quantity⟩,
  ⟨25,"PreviousIndexedBin",some 6,6,.integer⟩,
  ⟨26,"NextIndexedBin",some 6,6,.integer⟩,
  ⟨34,"ActiveBin",none,6,.integer⟩,
  ⟨50,"FeePips",none,6,.integer⟩,
  ⟨58,"BaseAsset",none,59,.asset⟩,
  ⟨60,"QuoteAsset",none,59,.asset⟩,
  ⟨62,"BinLiquidityCap",none,19,.quantity⟩,
  ⟨64,"InitialPrice",none,28,.decimal⟩,
  ⟨69,"ImpactCapBps",none,6,.integer⟩,
  ⟨70,"MinReserveBase",none,19,.quantity⟩,
  ⟨71,"MinReserveQuote",none,19,.quantity⟩,
  ⟨72,"MaxBinsPerSwap",none,6,.integer⟩]

abbrev typed := CodePoolABI.typed

-- C10 uses direct stack displacements. The only LDI64 values
-- in these ranges are the argument and result counts.
def offsets : List (Nat × Nat) := [(1,1),(8,3),(13,2)]

def numbers : List (Nat × NumericScalar.Scalar) := [
  (0,⟨.integer,0,0⟩),(9,⟨.integer,1,0⟩),(24,⟨.integer,64,0⟩),
  (29,⟨.integer,200001,0⟩),(30,⟨.integer,-200001,0⟩),(33,⟨.integer,200000,0⟩),
  (41,⟨.integer,28,0⟩),(37,⟨.quantity,0,0⟩),(42,⟨.decimal,1000000,0⟩),
  (43,⟨.decimal,1,0⟩),(63,⟨.decimal,0,0⟩),(79,⟨.integer,12,0⟩),(80,⟨.decimal,10000,0⟩)]

def check (f : File) :=
  CodePlanBlocks.check f && signatures f && paths.all (fun a => decide (typed f a)) &&
    offsets.all (fun a => scalar f a.1 == some a.2) &&
    numbers.all (fun a => decide (numeric f a.1 a.2))

structure Verified (f : File) : Prop where
  code : Bound f
  abi : signatures f = true
  fields : ∀ a ∈ paths, typed f a
  words : ∀ a ∈ offsets, scalar f a.1 = some a.2
  literals : ∀ a ∈ numbers, numeric f a.1 a.2

theorem verified {f : File} (ok : check f = true) : Verified f := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨code,abi⟩,path⟩,off⟩,num⟩ := ok
  exact ⟨CodePlanBlocks.bound code,abi,path,off,num⟩

end SoraSwap.CodePlanImage
