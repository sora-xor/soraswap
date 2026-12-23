/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRouteRecordABI
import SoraSwap.CodeC10Router
import SoraSwap.CodeData

/-!
DLMM pool calling conventions. The plan's CS1 tree has nine nodes,
but callers receive three words. The third word is the list handle.
Pool errors have explicit discriminants with gaps. Check the entire
table, the declaration and the referenced wire literal together.
-/
namespace SoraSwap.CodePoolABI
open CodeImage (File)
open CodeQuoteIR (Shape)
open CodeFlow (fetch)
open CodeRouteRecord (sameBytes sized identifier vector)
open CodeC10Literals (metadata callable Within kind size start data contents payload)
open CodeHeader (part)
open NoritoChecksum (little read crc)

def owner := "dlmm.dlmm_pool"
def plan : Shape := ⟨7134,368,4,3⟩
def view : Shape := ⟨4932,144,4,1⟩
def direction : Shape := ⟨6758,224,6,1⟩

def allocated (file : File) (f : Shape) :=
  f.root < (CodeImage.text file).size &&
    CodeC10Word.decode (fetch (CodeImage.text file) f.root) ==
      some (.immediate 0x20 31 31 (-Int.ofNat f.bytes))

/-- Integers in DLMM paths use KSV1 tag zero. Check that both the storage
    field and the wire schemas name the same entry. -/
def typed (f : File) (a : CodeData.Field) :=
  StateLayout.Field.mk a.name (a.key.map (fun _ => .integer)) (.scalar a.ty) ∈ StateLayout.fields f.owner ∧
  CodeC10Literals.schema f a.schema (if a.ty = .integer then 0 else if a.ty = .decimal then 1
    else CodeData.fieldType a.ty) ∧
  match a.key with
  | none => CodeC10Literals.stateKey f a.index a.name
  | some k => CodeC10Literals.schema f k 0 ∧ CodeC10Literals.mapName f a.index a.name

instance (f : File) (a : CodeData.Field) : Decidable (typed f a) := by
  unfold typed
  cases a.key <;> infer_instance

def planSignature (f : File) :=
  callable f {plan with results := 9} [[5,2],[5,2],[5,0],[5,0]]
    [[1,3,0,0,0],[5,2],[5,2],[4,64],[1,4,0,0,0],[5,0],[5,2],[5,2],[5,2]] &&
    allocated f plan

def viewSignature (f : File) :=
  callable f view [[5,2],[5,0],[5,2],[5,3]] [[5,2]] && allocated f view

def directionSignature (f : File) :=
  callable f direction [[5,7],[5,7],[5,2],[5,2],[5,0],[5,0]] [[5,2]] &&
    allocated f direction

def errors : List (Nat × String) := [
  (1,"IdenticalAssets"),(2,"InvalidFeePips"),(3,"InvalidBinStep"),
  (4,"InvalidBinId"),(5,"InvalidImpactCap"),(6,"InvalidMaxBinsPerSwap"),
  (7,"BinCapBelowBaseFloor"),(8,"BinCapBelowQuoteFloor"),(9,"PoolOwnerMismatch"),
  (11,"TooManyBins"),(12,"BinIndexCorrupt"),(13,"NoExecutableLiquidity"),
  (14,"ZeroLiquidity"),(15,"BaseReserveCap"),(16,"QuoteReserveCap"),
  (17,"PositionNotFound"),(18,"PositionOwnerMismatch"),(19,"PositionBinMismatch"),
  (20,"InvalidShares"),(21,"InsufficientPositionShares"),(22,"InsufficientSharesOut"),
  (23,"ZeroRemoval"),(28,"AssetNotInPool"),(29,"InsufficientInputUsed"),
  (30,"PartialFill"),(31,"Slippage"),(32,"InvalidCadence"),
  (33,"InvalidDrift"),(34,"InvalidEnabled"),(35,"UnexpectedRecipient"),
  (36,"InvalidAmount"),(37,"AdminAlreadyRenounced"),(38,"AdminRenounced"),
  (39,"LaunchpadExecutorMismatch"),(40,"InvalidAuthoritySeparation"),(41,"AssetDefinitionMissing"),
  (43,"WrongSide"),(44,"CustodySelfTransfer")]

def errorTable :=
  sized (identifier "DlmmPool::DlmmPoolError") ++
    sized (vector (errors.map (fun (k,s) => sized (identifier s) ++ sized (little 4 k))))

def declared (f : File) : Bool :=
  match metadata f 11 with
  | none => false
  | some h =>
    h.size ≥ 8 && part h.raw 0 8 == 3 &&
      match CodeHeader.next ⟨h.size - 8,h.raw >>> 64⟩ with
      | none => false
      | some (row,tail) => sameBytes row errorTable &&
        match CodeHeader.skip 2 tail with
        | none => false
        | some last => last.size == 0

def errorLiteral (f : File) :=
  Within f 4 ∧ kind f 4 = 0 ∧ size f 4 = 1007 ∧
    part f.raw (start f 4) 7 = 0xef030000010900 ∧
    part f.raw (data f 4) 23 = 0x0055a5141a7f75af0051ea29ce670e185b00003054524e ∧
    part f.raw (data f 4 + 23) 8 = 967 ∧ part f.raw (data f 4 + 39) 1 = 2 ∧
    part f.raw (data f 4 + 31) 8 = (crc (contents f 4)).toNat ∧
    part f.raw (data f 4 + 1007) 32 = read (PayloadHash.signing (payload f 4)) ∧
    contents f 4 = errorTable ∧ declared f = true

instance (f : File) : Decidable (errorLiteral f) := by
  unfold errorLiteral; infer_instance

def aborts (t : CodeFlow.Text) :=
  (List.range 6).map (fun i => fetch t (96+i)) ==
    [0x600000e0,0x20600000,0x20680000,0x20700000,0x20780000,0x60000004]

theorem codes :
    errors.lookup 28 = some "AssetNotInPool" ∧ errors.lookup 29 = some "InsufficientInputUsed" ∧
    errors.lookup 30 = some "PartialFill" ∧ errors.lookup 31 = some "Slippage" ∧
    errors.lookup 36 = some "InvalidAmount" ∧ errors.lookup 41 = some "AssetDefinitionMissing" := by
  decide +kernel

end SoraSwap.CodePoolABI
