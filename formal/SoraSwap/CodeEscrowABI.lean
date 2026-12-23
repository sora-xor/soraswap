/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEscrowBlocks
import SoraSwap.CodeRouteRecord

/-! The ConditionalEscrow callable shapes, KSV1 leaves and exact abort ABI. -/
namespace SoraSwap.CodeEscrowABI
open CodeImage (File)
open CodeRouteRecord (metadata sameBytes sized identifier vector callable)
open CodeBinding (Within kind size start data contents payload)
open CodeHeader (part)
open NoritoChecksum (little read crc)


def signatures (f : File) :=
  callable f ⟨1,64,2,1⟩ [[5,6],[5,0]] [[5,2]] &&
  callable f ⟨24,176,3,1⟩ [[5,6],[5,0],[5,3]] [[5,2]] &&
  callable f ⟨444,64,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨590,128,1,1⟩ [[5,6]] [[5,2]] &&
  callable f ⟨873,32,0,1⟩ [] [[5,7]] &&
  callable f ⟨891,96,1,7⟩ [[5,6]] [[1,6,0,0,0],[5,0],[5,2],[5,0],[5,0],[5,0],[5,0]] &&
  callable f ⟨1227,16,0,1⟩ [] [[5,0]] &&
  callable f ⟨1236,80,4,1⟩ [[5,7],[5,7],[5,8],[5,2]] [[6]] &&
  callable f ⟨1305,80,0,1⟩ [] [[5,2]] &&
  callable f ⟨1374,144,6,1⟩ [[5,6],[5,7],[5,8],[5,2],[5,0],[5,0]] [[6]] &&
  callable f ⟨1652,144,1,1⟩ [[5,6]] [[5,2]]

def fields : List CodeData.Field := [
  ⟨7,"EscrowStatus",some 6,8,.integer⟩,
  ⟨11,"EscrowConditionCode",some 6,8,.integer⟩,
  ⟨12,"EscrowExpirySlot",some 6,8,.integer⟩,
  ⟨14,"EscrowTaker",some 6,15,.account⟩,
  ⟨16,"EscrowAmount",some 6,17,.quantity⟩,
  ⟨19,"EscrowAcceptedSlot",some 6,8,.integer⟩,
  ⟨20,"EscrowAsset",some 6,21,.asset⟩,
  ⟨22,"EscrowContractId",none,15,.account⟩,
  ⟨26,"EscrowMaker",some 6,15,.account⟩,
  ⟨28,"EscrowRefundedSlot",some 6,8,.integer⟩]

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
  [(9,⟨.integer,1,0⟩),(13,⟨.integer,0,0⟩),(18,⟨.integer,2,0⟩),
   (25,⟨.quantity,0,0⟩),(27,⟨.integer,3,0⟩),(37,⟨.integer,4,0⟩)]

def constants : List (Nat × Nat) :=
  [(0,3),(1,1),(2,18446744073709551440),(3,256),(4,128),(5,160),(23,4),
   (24,176),(29,6),(34,18446744073709551472),(35,136),(36,144)]

def dataOK (f : File) :=
  decide (CodeData.mapName f 31 "trigger_event_json") &&
  decide (CodeData.mapName f 32 "escrow_id") &&
  decide (CodeData.mapName f 33 "condition_code") &&
  (fields.all fun a => decide (typed f a)) &&
  ([6,8,15,17,21].all fun i => decide (CodeData.literal f i 0x010900 CodeBinding.schemaTag 0)) &&
  (numbers.all fun (i,v) => decide (CodeQuoteLiterals.numeric f i v)) &&
  (constants.all fun (i,v) => decide (CodeBinding.scalar f i = some v))

def errors : List (Nat × String) := [
  (1,"EscrowMissing"),
  (2,"EscrowIncomplete"),
  (3,"EscrowAlreadyExists"),
  (4,"InvalidAmount"),
  (5,"InvalidExpiry"),
  (6,"InvalidCondition"),
  (7,"EscrowNotOpen"),
  (8,"ConditionMismatch"),
  (9,"EscrowExpired"),
  (10,"TakerMismatch"),
  (11,"MakerMismatch"),
  (12,"NoExpiry"),
  (13,"EscrowStillLive"),
  (14,"InvalidTriggerPayload"),
  (15,"SelfTransfer")]

def errorTable :=
  sized (identifier "ConditionalEscrow::EscrowError") ++
    sized (vector (errors.map (fun (k,s) => sized (identifier s) ++ sized (little 4 k))))

def declared (f : File) : Bool := Id.run do
  let some h := metadata f 11 | return false
  let some (row,rest) := CodeHeader.next ⟨h.size - 8,h.raw >>> 64⟩ | return false
  let some last := CodeHeader.skip 2 rest | return false
  return h.size ≥ 8 && part h.raw 0 8 == 3 && last.size == 0 && sameBytes row errorTable

def errorLiteral (f : File) :=
  Within f 10 ∧ kind f 10 = 0 ∧ size f 10 = 417 ∧
    part f.raw (start f 10) 7 = 0xa1010000010900 ∧
    part f.raw (data f 10) 23 = 0x0055a5141a7f75af0051ea29ce670e185b00003054524e ∧
    part f.raw (data f 10 + 23) 8 = 377 ∧ part f.raw (data f 10 + 39) 1 = 2 ∧
    part f.raw (data f 10 + 31) 8 = (crc (contents f 10)).toNat ∧
    part f.raw (data f 10 + 417) 32 = read (PayloadHash.signing (payload f 10)) ∧
    contents f 10 = errorTable ∧ declared f = true

instance (f : File) : Decidable (errorLiteral f) := by
  unfold errorLiteral; infer_instance

end SoraSwap.CodeEscrowABI
