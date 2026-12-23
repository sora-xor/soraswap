/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorBlocks
import SoraSwap.CodeRouteRecord

/-! The OperatorRegistry callable shapes, KSV1 leaves and exact abort ABI. -/
namespace SoraSwap.CodeOperatorABI
open CodeImage (File)
open CodeRouteRecord (metadata sameBytes sized identifier vector callable)
open CodeBinding (Within kind size start data contents payload)
open CodeHeader (part)
open NoritoChecksum (little read crc)

def signatures (f : File) :=
  callable f ⟨1,128,2,1⟩ [[5,6],[5,2]] [[6]] &&
  callable f ⟨252,48,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨287,96,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨374,128,2,1⟩ [[5,6],[5,2]] [[6]] &&
  callable f ⟨733,112,1,1⟩ [[5,6]] [[5,2]] &&
  callable f ⟨1018,112,3,1⟩ [[5,6],[5,0],[5,1]] [[6]] &&
  callable f ⟨1305,16,0,1⟩ [] [[5,0]] &&
  callable f ⟨1314,80,4,1⟩ [[5,7],[5,7],[5,8],[5,2]] [[6]] &&
  callable f ⟨1378,96,1,8⟩ [[5,6]] [[1,7,0,0,0],[5,0],[5,2],[5,2],[5,1],[5,0],[5,2],[5,0]] &&
  callable f ⟨1675,112,7,1⟩ [[5,6],[5,7],[5,8],[5,7],[5,8],[5,7],[5,2]] [[6]] &&
  callable f ⟨1933,128,2,1⟩ [[5,6],[5,2]] [[6]] &&
  callable f ⟨2310,80,1,1⟩ [[5,0]] [[6]] &&
  callable f ⟨2368,16,0,1⟩ [] [[5,6]] &&
  callable f ⟨2377,64,0,1⟩ [] [[5,0]] &&
  callable f ⟨2436,80,1,4⟩ [[5,6]] [[1,3,0,0,0],[5,2],[5,0],[5,0]] &&
  callable f ⟨2546,160,1,1⟩ [[5,6]] [[5,2]]

def fields : List CodeData.Field := [
  ⟨12,"OperatorOwner",some 3,7,.account⟩,
  ⟨13,"OperatorBondAsset",some 3,5,.asset⟩,
  ⟨14,"OperatorBondVault",some 3,7,.account⟩,
  ⟨4,"OperatorFeeAsset",some 3,5,.asset⟩,
  ⟨6,"OperatorFeeVault",some 3,7,.account⟩,
  ⟨16,"OperatorMinBond",some 3,10,.quantity⟩,
  ⟨15,"OperatorBonded",some 3,10,.quantity⟩,
  ⟨20,"OperatorHealthBps",some 3,21,.decimal⟩,
  ⟨25,"OperatorLastHeartbeatSlot",some 3,19,.integer⟩,
  ⟨9,"OperatorFeesAccrued",some 3,10,.quantity⟩,
  ⟨17,"OperatorJailed",some 3,19,.integer⟩,
  ⟨29,"OperatorUnbonding",some 3,10,.quantity⟩,
  ⟨31,"OperatorUnbondReleaseSlot",some 3,19,.integer⟩,
  ⟨34,"RegistrySetting",some 3,19,.integer⟩]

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
  [(1,⟨.quantity,0,0⟩),(18,⟨.integer,0,0⟩),(22,⟨.decimal,5000,0⟩),
   (23,⟨.decimal,0,0⟩),(24,⟨.integer,1,0⟩),(26,⟨.decimal,10000,0⟩),
   (28,⟨.decimal,1,0⟩),(32,⟨.integer,28,0⟩),(35,⟨.integer,1000000,0⟩),
   (37,⟨.integer,7200,0⟩)]

def constants : List (Nat × Nat) :=
  [(0,1),(8,4),(11,128),(27,7),(30,0),(38,3),(39,18446744073709551456),
   (40,144),(41,256),(42,160)]

/-- The constant key record embeds the same Name frame returned by the
key helper. Pin its KRV1 header and check the frame, CRC and payload. -/
def delayKey (f : File) :=
  CodeData.mapName f 36 "unbond_delay_slots" ∧ size f 36 = 59 ∧
    Within f 33 ∧ kind f 33 = 0 ∧ size f 33 = 189 ∧
    part f.raw (start f 33) 30 = 0x3b7dc9a33543b4373ee42da5c5b9741800003054524ebd000000010900 ∧
    part f.raw (data f 33 + 23) 8 = 149 ∧ part f.raw (data f 33 + 39) 1 = 0 ∧
    part f.raw (data f 33 + 31) 8 = (crc (contents f 33)).toNat ∧
    part f.raw (data f 33 + 40) 51 = 0x62020001cb88360c397470a6031090be955531dbd5e054096d9418e0e25d2c257de5c9ed3156524b000000000000008d ∧
    part f.raw (start f 33 + 98) 98 = part f.raw (start f 36) 98 ∧
    part f.raw (data f 33 + 189) 32 = read (PayloadHash.signing (payload f 33))

instance (f : File) : Decidable (delayKey f) := by
  unfold delayKey; infer_instance

def dataOK (f : File) :=
  decide (delayKey f) && (fields.all fun a => decide (typed f a)) &&
  ([3,5,7,10,19,21].all fun i => decide (CodeData.literal f i 0x010900 CodeBinding.schemaTag 0)) &&
  (numbers.all fun (i,v) => decide (CodeQuoteLiterals.numeric f i v)) &&
  (constants.all fun (i,v) => decide (CodeBinding.scalar f i = some v))

def errors : List (Nat × String) := [
  (1,"OperatorMissing"),
  (2,"OperatorMismatch"),
  (3,"OperatorAlreadyExists"),
  (4,"InvalidMinimumBond"),
  (5,"InvalidBond"),
  (6,"IncompleteBondConfiguration"),
  (7,"BondBelowMinimum"),
  (8,"InvalidHeartbeatSlot"),
  (9,"HeartbeatFromFuture"),
  (10,"InvalidHealth"),
  (11,"InvalidFees"),
  (12,"OperatorJailed"),
  (13,"IncompleteFeeConfiguration"),
  (14,"NoFeesAccrued"),
  (15,"InsufficientBond"),
  (16,"NoUnbondPending"),
  (17,"UnbondNotReleased"),
  (18,"InvalidUnbondDelay"),
  (19,"SelfTransfer"),
  (20,"InvalidAssetPrecision")]

def errorTable :=
  sized (identifier "OperatorRegistry::OperatorError") ++
    sized (vector (errors.map (fun (k,s) => sized (identifier s) ++ sized (little 4 k))))

def declared (f : File) : Bool := Id.run do
  let some h := metadata f 11 | return false
  let some rest := CodeHeader.skip 2 ⟨h.size - 8,h.raw >>> 64⟩ | return false
  let some (row,last) := CodeHeader.next rest | return false
  return h.size ≥ 8 && part h.raw 0 8 == 3 && last.size == 0 && sameBytes row errorTable

def errorLiteral (f : File) :=
  Within f 2 ∧ kind f 2 = 0 ∧ size f 2 = 582 ∧
    part f.raw (start f 2) 7 = 0x46020000010900 ∧
    part f.raw (data f 2) 23 = 0x0055a5141a7f75af0051ea29ce670e185b00003054524e ∧
    part f.raw (data f 2 + 23) 8 = 542 ∧ part f.raw (data f 2 + 39) 1 = 2 ∧
    part f.raw (data f 2 + 31) 8 = (crc (contents f 2)).toNat ∧
    part f.raw (data f 2 + 582) 32 = read (PayloadHash.signing (payload f 2)) ∧
    contents f 2 = errorTable ∧ declared f = true

instance (f : File) : Decidable (errorLiteral f) := by
  unfold errorLiteral; infer_instance

end SoraSwap.CodeOperatorABI
