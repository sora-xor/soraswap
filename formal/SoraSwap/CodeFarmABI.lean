/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmBlocks
import SoraSwap.CodeRouteRecord

/-! The Farm callable shapes, KSV1 leaves and exact abort ABI. -/
namespace SoraSwap.CodeFarmABI
open CodeImage (File)
open CodeRouteRecord (metadata sameBytes sized identifier vector callable)
open CodeBinding (Within kind size start data contents payload)
open CodeHeader (part)
open NoritoChecksum (little read crc)

def signatures (f : File) :=
  callable f ⟨1,128,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨519,64,2,1⟩ [[5,6],[5,7]] [[6]] &&
  callable f ⟨619,48,1,1⟩ [[5,2]] [[5,1]] &&
  callable f ⟨700,48,1,1⟩ [[5,1]] [[5,2]] &&
  callable f ⟨759,144,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨1070,64,0,5⟩ [] [[1,4,0,0,0],[5,8],[5,8],[5,7],[5,2]] &&
  callable f ⟨1115,80,0,5⟩ [] [[1,4,0,0,0],[5,0],[5,0],[5,0],[5,1]] &&
  callable f ⟨1169,112,1,1⟩ [[5,2]] [[5,2]] &&
  callable f ⟨1256,64,4,1⟩ [[5,8],[5,8],[5,7],[5,2]] [[6]] &&
  callable f ⟨1392,16,0,1⟩ [] [[5,0]] &&
  callable f ⟨1401,112,1,9⟩ [[5,6]] [[1,8,0,0,0],[5,0],[5,2],[5,2],[5,2],[5,2],[5,2],[5,2],[5,2]] &&
  callable f ⟨1602,80,4,1⟩ [[5,7],[5,7],[5,8],[5,2]] [[6]] &&
  callable f ⟨1671,64,1,3⟩ [[5,6]] [[1,2,0,0,0],[5,0],[5,1]] &&
  callable f ⟨1790,128,2,1⟩ [[5,6],[5,2]] [[6]] &&
  callable f ⟨2093,48,0,1⟩ [] [[5,2]] &&
  callable f ⟨2117,112,1,1⟩ [[5,0]] [[5,2]] &&
  callable f ⟨2472,128,2,1⟩ [[5,6],[5,2]] [[6]]

def fields : List CodeData.Field := [
  ⟨34,"StakeAsset",none,27,.asset⟩,
  ⟨26,"RewardAsset",none,27,.asset⟩,
  ⟨29,"Treasury",none,22,.account⟩,
  ⟨35,"RewardRate",none,2,.quantity⟩,
  ⟨15,"TotalStaked",none,2,.quantity⟩,
  ⟨38,"RewardBudget",none,2,.quantity⟩,
  ⟨31,"RewardDistributed",none,2,.quantity⟩,
  ⟨36,"CurrentSlot",none,4,.integer⟩,
  ⟨37,"LastAccrualSlot",none,4,.integer⟩,
  ⟨3,"GlobalRewardIndex",none,4,.integer⟩,
  ⟨16,"RewardIndexRemainder",none,7,.decimal⟩,
  ⟨17,"RewardIndexBasis",none,2,.quantity⟩,
  ⟨20,"PositionOwner",some 0,22,.account⟩,
  ⟨1,"StakeOf",some 0,2,.quantity⟩,
  ⟨14,"Accrued",some 0,2,.quantity⟩,
  ⟨5,"RewardDebt",some 0,4,.integer⟩,
  ⟨6,"CarryDebt",some 0,7,.decimal⟩,
  ⟨32,"PositionClaimed",some 0,2,.quantity⟩]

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
  [(8,⟨.quantity,0,0⟩),(10,⟨.decimal,0,0⟩),(11,⟨.integer,1000000000,0⟩),
   (12,⟨.decimal,1000000000,0⟩),(13,⟨.integer,28,0⟩),(19,⟨.integer,0,0⟩),
   (28,⟨.decimal,1,0⟩),(39,⟨.integer,1,0⟩)]

def constants : List (Nat × Nat) :=
  [(9,1),(18,128),(23,18446744073709551472),(24,2),(25,256),(30,4),(33,144),(40,8)]

def dataOK (f : File) :=
  (fields.all fun a => decide (typed f a)) &&
  ([0,2,4,7,22,27].all fun i => decide (CodeData.literal f i 0x010900 CodeBinding.schemaTag 0)) &&
  (numbers.all fun (i,v) => decide (CodeQuoteLiterals.numeric f i v)) &&
  (constants.all fun (i,v) => decide (CodeBinding.scalar f i = some v))

def errors : List (Nat × String) := [
  (1,"PositionMissing"),
  (2,"StakerMismatch"),
  (3,"SlotRewind"),
  (4,"InvalidRewardAmount"),
  (5,"InvalidStakeAmount"),
  (6,"InsufficientStake"),
  (7,"NoReward"),
  (8,"InvalidQuantityConversion"),
  (9,"RewardAssetMissing"),
  (10,"SelfTransfer")]

def errorTable :=
  sized (identifier "Farm::FarmError") ++
    sized (vector (errors.map (fun (k,s) => sized (identifier s) ++ sized (little 4 k))))

def declared (f : File) : Bool := Id.run do
  let some h := metadata f 11 | return false
  let some (row,tail) := CodeHeader.next ⟨h.size - 8,h.raw >>> 64⟩ | return false
  let some last := CodeHeader.skip 2 tail | return false
  return h.size ≥ 8 && part h.raw 0 8 == 3 && last.size == 0 && sameBytes row errorTable

def errorLiteral (f : File) :=
  Within f 21 ∧ kind f 21 = 0 ∧ size f 21 = 303 ∧
    part f.raw (start f 21) 7 = 0x2f010000010900 ∧
    part f.raw (data f 21) 23 = 0x0055a5141a7f75af0051ea29ce670e185b00003054524e ∧
    part f.raw (data f 21 + 23) 8 = 263 ∧ part f.raw (data f 21 + 39) 1 = 2 ∧
    part f.raw (data f 21 + 31) 8 = (crc (contents f 21)).toNat ∧
    part f.raw (data f 21 + 303) 32 = read (PayloadHash.signing (payload f 21)) ∧
    contents f 21 = errorTable ∧ declared f = true

instance (f : File) : Decidable (errorLiteral f) := by
  unfold errorLiteral; infer_instance

end SoraSwap.CodeFarmABI
