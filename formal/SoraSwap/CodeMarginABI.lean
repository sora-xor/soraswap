/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginBlocks
import SoraSwap.CodeRouteRecord

/-! The PortfolioMargin callable shapes, KSV1 leaves and exact abort ABI. -/
namespace SoraSwap.CodeMarginABI
open CodeImage (File)
open CodeRouteRecord (metadata sameBytes sized identifier vector callable)
open CodeBinding (Within kind size start data contents payload)
open CodeHeader (part)
open NoritoChecksum (little read crc)

def signatures (f : File) :=
  callable f ⟨1,80,1,6⟩ [[5,6]] [[1,5,0,0,0],[5,0],[5,2],[5,2],[5,1],[5,0]] &&
  callable f ⟨210,80,1,1⟩ [[5,6]] [[5,6]] &&
  callable f ⟨275,96,3,1⟩ [[5,6],[5,6],[5,2]] [[6]] &&
  callable f ⟨387,64,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨442,64,2,1⟩ [[5,6],[5,6]] [[6]] &&
  callable f ⟨482,96,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨569,48,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨604,64,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨645,144,3,1⟩ [[5,6],[5,6],[5,2]] [[6]] &&
  callable f ⟨976,48,1,1⟩ [[5,6]] [[5,2]] &&
  callable f ⟨1033,192,1,1⟩ [[5,6]] [[5,2]] &&
  callable f ⟨1644,48,1,1⟩ [[5,6]] [[5,1]] &&
  callable f ⟨1701,48,1,1⟩ [[5,6]] [[5,1]] &&
  callable f ⟨1720,112,3,1⟩ [[5,6],[5,6],[5,2]] [[6]] &&
  callable f ⟨1898,16,0,1⟩ [] [[5,0]] &&
  callable f ⟨1907,80,1,1⟩ [[5,6]] [[5,7]] &&
  callable f ⟨1974,64,1,4⟩ [[5,6]] [[1,3,0,0,0],[5,0],[5,1],[5,1]] &&
  callable f ⟨2095,80,4,1⟩ [[5,6],[5,7],[5,7],[5,2]] [[6]] &&
  callable f ⟨2226,128,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨2503,96,5,1⟩ [[5,6],[5,8],[5,7],[5,1],[5,1]] [[6]] &&
  callable f ⟨2676,112,3,1⟩ [[5,6],[5,6],[5,2]] [[6]] &&
  callable f ⟨2813,96,2,1⟩ [[5,6],[5,1]] [[6]] &&
  callable f ⟨2878,144,2,1⟩ [[5,6],[5,2]] [[6]]

def fields : List CodeData.Field := [
  ⟨20,"MarketOwner",some 0,19,.account⟩,
  ⟨33,"MarketCollateralAsset",some 0,34,.asset⟩,
  ⟨23,"MarketCollateralVault",some 0,19,.account⟩,
  ⟨39,"MarketRiskWeightBps",some 0,7,.decimal⟩,
  ⟨32,"MarketLiquidationThresholdBps",some 0,7,.decimal⟩,
  ⟨37,"MarketLiquidationPenaltyBps",some 0,7,.decimal⟩,
  ⟨1,"AccountOwner",some 0,19,.account⟩,
  ⟨15,"AccountMarket",some 0,0,.name⟩,
  ⟨3,"AccountCollateral",some 0,4,.quantity⟩,
  ⟨5,"AccountExposure",some 0,4,.quantity⟩,
  ⟨18,"AccountExposureApproval",some 0,4,.quantity⟩,
  ⟨6,"AccountHealthBps",some 0,7,.decimal⟩,
  ⟨8,"LiquidationCount",some 0,9,.integer⟩]

def layout (a : CodeData.Field) : StateLayout.Field :=
  ⟨a.name,a.key.map (fun _ => .name),.scalar a.ty⟩

def typed (f : File) (a : CodeData.Field) :=
  layout a ∈ StateLayout.fields f.owner ∧
  CodeOrigin.schema f a.schema (if a.ty = .integer then 0 else if a.ty = .decimal then 1 else CodeData.fieldType a.ty) ∧
  match a.key with
  | none => CodeBinding.stateKey f a.index = some a.name
  | some k => CodeOrigin.schema f k 12 ∧ CodeData.mapName f a.index a.name

instance (f : File) (a : CodeData.Field) : Decidable (typed f a) := by
  unfold typed
  cases a.key <;> infer_instance

def numbers : List (Nat × NumericScalar.Scalar) :=
  [(2,⟨.integer,1,0⟩),(11,⟨.integer,0,0⟩),(12,⟨.quantity,0,0⟩),(13,⟨.decimal,10000,0⟩),
   (36,⟨.integer,28,0⟩),(38,⟨.decimal,500,0⟩),(41,⟨.decimal,0,0⟩),(42,⟨.decimal,1,0⟩),
   (43,⟨.decimal,10^28,0⟩),(44,⟨.decimal,100000000,0⟩),(45,⟨.decimal,2000,0⟩)]

def constants : List (Nat × Nat) :=
  [(10,5),(14,1),(16,2),(21,18446744073709551472),(22,128),(24,4),(25,144),
   (26,18446744073709551424),(27,272),(28,176),(29,304),(30,264),(31,136),
   (35,192),(40,3),(46,256)]

def dataOK (f : File) :=
  (fields.all fun a => decide (typed f a)) &&
  ([0,4,7,9,19,34].all fun i => decide (CodeData.literal f i 0x010900 CodeBinding.schemaTag 0)) &&
  (numbers.all fun (i,v) => decide (CodeQuoteLiterals.numeric f i v)) &&
  (constants.all fun (i,v) => decide (CodeBinding.scalar f i = some v))

def errors : List (Nat × String) := [
  (1,"MarketMissing"),
  (2,"MarketAlreadyExists"),
  (3,"InvalidRiskWeight"),
  (4,"InvalidLiquidationThreshold"),
  (5,"AccountMissing"),
  (6,"AccountOwnerMismatch"),
  (7,"AccountMarketMismatch"),
  (8,"MarketOwnerMismatch"),
  (9,"InvalidCollateral"),
  (10,"InsufficientCollateral"),
  (11,"InvalidExposure"),
  (12,"InsufficientExposure"),
  (13,"MarginUnhealthy"),
  (14,"AccountHealthy"),
  (15,"IncompleteMarketConfiguration"),
  (16,"ExposureNotApproved"),
  (17,"ApprovalBelowLockedExposure"),
  (18,"InvalidLiquidationPenalty"),
  (19,"SelfTransfer")]

def errorTable :=
  sized (identifier "PortfolioMargin::MarginError") ++
    sized (vector (errors.map (fun (k,s) => sized (identifier s) ++ sized (little 4 k))))

def declared (f : File) : Bool := Id.run do
  let some h := metadata f 11 | return false
  let some rest := CodeHeader.skip 1 ⟨h.size - 8,h.raw >>> 64⟩ | return false
  let some (row,tail) := CodeHeader.next rest | return false
  let some (_,last) := CodeHeader.next tail | return false
  return h.size ≥ 8 && part h.raw 0 8 == 3 && last.size == 0 && sameBytes row errorTable

def errorLiteral (f : File) :=
  Within f 17 ∧ kind f 17 = 0 ∧ size f 17 = 597 ∧
    part f.raw (start f 17) 7 = 0x55020000010900 ∧
    part f.raw (data f 17) 23 = 0x0055a5141a7f75af0051ea29ce670e185b00003054524e ∧
    part f.raw (data f 17 + 23) 8 = 557 ∧ part f.raw (data f 17 + 39) 1 = 2 ∧
    part f.raw (data f 17 + 31) 8 = (crc (contents f 17)).toNat ∧
    part f.raw (data f 17 + 597) 32 = read (PayloadHash.signing (payload f 17)) ∧
    contents f 17 = errorTable ∧ declared f = true

instance (f : File) : Decidable (errorLiteral f) := by
  unfold errorLiteral; infer_instance

end SoraSwap.CodeMarginABI
