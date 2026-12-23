/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaBlocks
import SoraSwap.CodeRouteRecord

/-! The RwaMarket callable shapes, KSV1 leaves and exact abort ABI. -/
namespace SoraSwap.CodeRwaABI
open CodeImage (File)
open CodeRouteRecord (metadata sameBytes sized identifier vector callable)
open CodeBinding (Within kind size start data contents payload)
open CodeHeader (part)
open NoritoChecksum (little read crc)


def signatures (f : File) :=
  callable f ⟨1,96,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨94,48,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨129,144,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨479,96,5,1⟩ [[5,6],[5,8],[5,8],[5,1],[5,2]] [[6]] &&
  callable f ⟨681,64,1,1⟩ [[5,6]] [[5,6]] &&
  callable f ⟨1087,112,4,1⟩ [[5,6],[5,1],[5,2],[5,0]] [[6]] &&
  callable f ⟨1219,176,3,1⟩ [[5,6],[5,6],[5,2]] [[6]] &&
  callable f ⟨1923,64,1,1⟩ [[5,6]] [[5,2]] &&
  callable f ⟨2150,96,2,1⟩ [[5,6],[5,0]] [[6]] &&
  callable f ⟨2215,192,1,1⟩ [[5,6]] [[5,2]] &&
  callable f ⟨2846,48,1,1⟩ [[5,6]] [[5,0]]

def fields : List CodeData.Field := [
  ⟨2,"MarketController",some 1,3,.account⟩,
  ⟨10,"RedemptionStatus",some 1,11,.integer⟩,
  ⟨13,"RedemptionOwner",some 1,3,.account⟩,
  ⟨14,"RedemptionShareAsset",some 1,15,.asset⟩,
  ⟨16,"RedemptionShares",some 1,17,.quantity⟩,
  ⟨18,"MarketReservedShares",some 1,17,.quantity⟩,
  ⟨24,"MarketShareAsset",some 1,15,.asset⟩,
  ⟨25,"MarketNavAsset",some 1,15,.asset⟩,
  ⟨26,"MarketNavPerShare",some 1,27,.decimal⟩,
  ⟨28,"MarketTotalShares",some 1,17,.quantity⟩,
  ⟨29,"MarketStatus",some 1,11,.integer⟩,
  ⟨30,"RedemptionMarket",some 1,1,.name⟩,
  ⟨31,"RedemptionPayout",some 1,17,.quantity⟩,
  ⟨33,"RedemptionNavPerShare",some 1,27,.decimal⟩,
  ⟨34,"RedemptionDeadlineSlot",some 1,11,.integer⟩,
  ⟨46,"MarketSettlementWindowSlots",some 1,11,.integer⟩]

def layout (a : CodeData.Field) : StateLayout.Field :=
  ⟨a.name,some .name,.scalar a.ty⟩

def typed (f : File) (a : CodeData.Field) :=
  layout a ∈ StateLayout.fields f.owner ∧ a.key = some 1 ∧
  CodeOrigin.schema f a.schema (if a.ty = .integer then 0 else
    if a.ty = .decimal then 1 else CodeData.fieldType a.ty) ∧
  CodeOrigin.schema f 1 12 ∧ CodeData.mapName f a.index a.name

instance (f : File) (a : CodeData.Field) : Decidable (typed f a) := by
  unfold typed; infer_instance

def numbers : List (Nat × NumericScalar.Scalar) :=
  [(12,⟨.integer,1,0⟩),(19,⟨.integer,3,0⟩),(21,⟨.integer,0,0⟩),
   (22,⟨.decimal,0,0⟩),(23,⟨.quantity,0,0⟩),(43,⟨.decimal,1,0⟩),
   (45,⟨.integer,28,0⟩),(47,⟨.integer,1000000,0⟩),(52,⟨.integer,2,0⟩),(54,⟨.integer,7200,0⟩)]

def constants : List (Nat × Nat) :=
  [(0,1),(5,18446744073709551472),(6,256),(7,128),(8,136),
   (9,264),(20,144),(36,18446744073709551440),(37,288),(38,160),
   (39,168),(40,280),(41,152),(42,296),(44,176),
   (48,18446744073709551424),(49,304),(50,184),(51,312),(53,192)]

def dataOK (f : File) :=
  (fields.all fun a => decide (typed f a)) &&
  ([1,3,11,15,17,27].all fun i => decide (CodeData.literal f i 0x010900 CodeBinding.schemaTag 0)) &&
  (numbers.all fun (i,v) => decide (CodeQuoteLiterals.numeric f i v)) &&
  (constants.all fun (i,v) => decide (CodeBinding.scalar f i = some v))

def errors : List (Nat × String) := [
  (1,"MarketMissing"),
  (2,"ControllerMismatch"),
  (3,"MarketAlreadyExists"),
  (4,"InvalidNav"),
  (5,"InvalidShares"),
  (6,"InvalidMarketStatus"),
  (7,"MarketNotActive"),
  (8,"RedemptionAlreadyExists"),
  (9,"RedemptionMissing"),
  (10,"RedemptionNotOpen"),
  (11,"RedemptionOwnerMismatch"),
  (12,"IncompleteMarketConfiguration"),
  (13,"InsufficientOutstandingShares"),
  (14,"RedemptionBelowMinimumUnit"),
  (15,"SettlementDeadlinePassed"),
  (16,"InvalidSettlementWindow")]

def errorTable :=
  sized (identifier "RwaMarket::RwaError") ++
    sized (vector (errors.map (fun (k,s) => sized (identifier s) ++ sized (little 4 k))))

def declared (f : File) : Bool := Id.run do
  let some h := metadata f 11 | return false
  let some third := CodeHeader.skip 2 ⟨h.size - 8,h.raw >>> 64⟩ | return false
  let some (row,last) := CodeHeader.next third | return false
  return h.size ≥ 8 && part h.raw 0 8 == 3 && last.size == 0 && sameBytes row errorTable

def errorLiteral (f : File) :=
  Within f 4 ∧ kind f 4 = 0 ∧ size f 4 = 517 ∧
    part f.raw (start f 4) 7 = 0x05020000010900 ∧
    part f.raw (data f 4) 23 = 0x0055a5141a7f75af0051ea29ce670e185b00003054524e ∧
    part f.raw (data f 4 + 23) 8 = 477 ∧ part f.raw (data f 4 + 39) 1 = 2 ∧
    part f.raw (data f 4 + 31) 8 = (crc (contents f 4)).toNat ∧
    part f.raw (data f 4 + 517) 32 = read (PayloadHash.signing (payload f 4)) ∧
    contents f 4 = errorTable ∧ declared f = true

instance (f : File) : Decidable (errorLiteral f) := by
  unfold errorLiteral; infer_instance

end SoraSwap.CodeRwaABI
