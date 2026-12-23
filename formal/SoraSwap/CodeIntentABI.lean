/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentBlocks
import SoraSwap.CodeRouteRecord

/-! The IntentSettlementRouter callable shapes, KSV1 leaves and exact abort ABI. -/
namespace SoraSwap.CodeIntentABI
open CodeImage (File)
open CodeRouteRecord (metadata sameBytes sized identifier vector callable)
open CodeBinding (Within kind size start data contents payload)
open CodeHeader (part)
open NoritoChecksum (little read crc)


def signatures (f : File) :=
  callable f ⟨1,80,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨160,48,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨195,112,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨419,64,2,1⟩ [[5,8],[5,2]] [[5,0]] &&
  callable f ⟨485,208,2,1⟩ [[5,6],[5,2]] [[6]] &&
  callable f ⟨1178,64,2,1⟩ [[5,7],[5,7]] [[6]] &&
  callable f ⟨1230,80,1,1⟩ [[5,6]] [[5,7]] &&
  callable f ⟨1297,128,1,11⟩ [[5,6]] [[1,10,0,0,0],[5,0],[5,0],[5,2],[5,2],[5,0],[5,0],[5,0],[5,0],[5,2],[5,2]] &&
  callable f ⟨1705,16,0,1⟩ [] [[5,0]] &&
  callable f ⟨1714,80,4,1⟩ [[5,7],[5,7],[5,8],[5,2]] [[6]] &&
  callable f ⟨1783,176,8,1⟩ [[5,6],[5,8],[5,8],[5,2],[5,2],[5,0],[5,0],[5,0]] [[6]] &&
  callable f ⟨2168,48,0,3⟩ [] [[1,2,0,0,0],[5,7],[5,7]]

def fields : List CodeData.Field := [
  ⟨2,"IntentInputAsset",some 1,14,.asset⟩,
  ⟨4,"IntentOutputAsset",some 1,14,.asset⟩,
  ⟨5,"IntentAmountIn",some 1,13,.quantity⟩,
  ⟨6,"IntentMinOut",some 1,13,.quantity⟩,
  ⟨7,"IntentSolverFeeBps",some 1,11,.integer⟩,
  ⟨8,"IntentDeadlineSlot",some 1,11,.integer⟩,
  ⟨9,"IntentStatus",some 1,11,.integer⟩,
  ⟨10,"IntentOwner",some 1,16,.account⟩,
  ⟨15,"RouterCustodyAccount",none,16,.account⟩,
  ⟨35,"RouterFeeAccount",none,16,.account⟩,
  ⟨37,"IntentSolver",some 1,16,.account⟩,
  ⟨38,"IntentAmountOut",some 1,13,.quantity⟩,
  ⟨39,"IntentSolverFee",some 1,13,.quantity⟩,
  ⟨40,"IntentFillSlot",some 1,11,.integer⟩,
  ⟨42,"IntentNonce",some 1,11,.integer⟩]

def layout (a : CodeData.Field) : StateLayout.Field :=
  ⟨a.name,a.key.map (fun _ => .name),.scalar a.ty⟩

def typed (f : File) (a : CodeData.Field) :=
  layout a ∈ StateLayout.fields f.owner ∧
  CodeOrigin.schema f a.schema (if a.ty = .integer then 0 else CodeData.fieldType a.ty) ∧
  match a.key with
  | none => CodeBinding.stateKey f a.index = some a.name
  | some k => CodeOrigin.schema f k 12 ∧ CodeData.mapName f a.index a.name

instance (f : File) (a : CodeData.Field) : Decidable (typed f a) := by
  unfold typed
  cases a.key <;> infer_instance

def numbers : List (Nat × NumericScalar.Scalar) :=
  [(12,⟨.integer,1,0⟩),(18,⟨.integer,3,0⟩),(19,⟨.integer,0,0⟩),
   (20,⟨.quantity,0,0⟩),(21,⟨.decimal,1,0⟩),(22,⟨.integer,28,0⟩),
   (34,⟨.decimal,10000,0⟩),(36,⟨.integer,2,0⟩),(47,⟨.integer,10000,0⟩)]

def constants : List (Nat × Nat) :=
  [(0,1),(17,4),(23,18446744073709551408),(24,128),(25,136),(26,144),(27,288),
   (28,160),(29,192),(30,280),(31,152),(32,320),(33,2),(41,208),
   (43,10),(44,18446744073709551440),(45,256),(46,176)]

def dataOK (f : File) :=
  (fields.all fun a => decide (typed f a)) &&
  ([1,11,13,14,16].all fun i => decide (CodeData.literal f i 0x010900 CodeBinding.schemaTag 0)) &&
  (numbers.all fun (i,v) => decide (CodeQuoteLiterals.numeric f i v)) &&
  (constants.all fun (i,v) => decide (CodeBinding.scalar f i = some v))

def errors : List (Nat × String) := [
  (1,"IntentMissing"),
  (2,"OwnerMismatch"),
  (3,"IntentAlreadyExists"),
  (4,"IdenticalAssets"),
  (5,"InvalidAmountIn"),
  (6,"InvalidMinimumOutput"),
  (7,"InvalidSolverFee"),
  (8,"InvalidDeadline"),
  (9,"InvalidNonce"),
  (10,"IntentNotOpen"),
  (11,"InsufficientOutput"),
  (12,"IntentExpired"),
  (13,"IntentIncomplete"),
  (14,"InvalidAssetPrecision"),
  (15,"AssetDefinitionMissing"),
  (16,"SelfTransfer")]

def errorTable :=
  sized (identifier "IntentSettlementRouter::IntentError") ++
    sized (vector (errors.map (fun (k,s) => sized (identifier s) ++ sized (little 4 k))))

def declared (f : File) : Bool := Id.run do
  let some h := metadata f 11 | return false
  let some (row,rest) := CodeHeader.next ⟨h.size - 8,h.raw >>> 64⟩ | return false
  let some last := CodeHeader.skip 2 rest | return false
  return h.size ≥ 8 && part h.raw 0 8 == 3 && last.size == 0 && sameBytes row errorTable

def errorLiteral (f : File) :=
  Within f 3 ∧ kind f 3 = 0 ∧ size f 3 = 468 ∧
    part f.raw (start f 3) 7 = 0xd4010000010900 ∧
    part f.raw (data f 3) 23 = 0x0055a5141a7f75af0051ea29ce670e185b00003054524e ∧
    part f.raw (data f 3 + 23) 8 = 428 ∧ part f.raw (data f 3 + 39) 1 = 2 ∧
    part f.raw (data f 3 + 31) 8 = (crc (contents f 3)).toNat ∧
    part f.raw (data f 3 + 468) 32 = read (PayloadHash.signing (payload f 3)) ∧
    contents f 3 = errorTable ∧ declared f = true

instance (f : File) : Decidable (errorLiteral f) := by
  unfold errorLiteral; infer_instance

end SoraSwap.CodeIntentABI
