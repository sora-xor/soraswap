/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBridgeBlocks
import SoraSwap.CodeRouteRecord

/-! The SccpBridge callable shapes, KSV1 leaves and exact abort ABI. -/
namespace SoraSwap.CodeBridgeABI
open CodeImage (File)
open CodeRouteRecord (metadata sameBytes sized identifier vector callable)
open CodeBinding (Within kind size start data contents payload)
open CodeHeader (part)
open NoritoChecksum (little read crc)


def signatures (f : File) :=
  callable f ⟨427,64,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨686,48,0,1⟩ [] [[6]] &&
  callable f ⟨722,64,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨765,64,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨1130,48,1,1⟩ [[5,8]] [[5,0]] &&
  callable f ⟨1187,80,1,1⟩ [[5,6]] [[5,0]] &&
  callable f ⟨1252,48,1,1⟩ [[5,6]] [[5,2]] &&
  callable f ⟨1676,176,4,1⟩ [[5,6],[5,6],[5,7],[5,2]] [[6]] &&
  callable f ⟨2263,176,4,1⟩ [[5,6],[5,6],[5,6],[5,2]] [[5,0]] &&
  callable f ⟨3209,80,4,1⟩ [[5,7],[5,7],[5,8],[5,2]] [[6]] &&
  callable f ⟨3560,144,4,1⟩ [[5,6],[5,8],[5,0],[5,0]] [[6]] &&
  callable f ⟨3937,80,1,1⟩ [[5,6]] [[5,6]] &&
  callable f ⟨4087,80,1,1⟩ [[5,6]] [[5,8]] &&
  callable f ⟨4288,80,1,1⟩ [[5,6]] [[5,7]]

def fields : List CodeData.Field := [
  ⟨4,"RouteAssetKey",some 3,3,.name⟩,
  ⟨17,"RouteEnabled",some 3,14,.integer⟩,
  ⟨18,"BridgeProofAuthority",none,19,.account⟩,
  ⟨22,"RegisteredAsset",some 3,31,.asset⟩,
  ⟨23,"AssetRegistrant",some 3,19,.account⟩,
  ⟨27,"RouteOwner",some 3,19,.account⟩,
  ⟨28,"AssetDecimals",some 3,14,.integer⟩,
  ⟨32,"GuardianPausedAsset",some 31,14,.integer⟩,
  ⟨33,"AssetHomeDomain",some 3,14,.integer⟩,
  ⟨34,"AssetLockedTotal",some 3,35,.quantity⟩,
  ⟨37,"TreasuryAccount",none,19,.account⟩,
  ⟨40,"ConsumedInbound",some 3,14,.integer⟩,
  ⟨44,"RegistryEnabled",none,14,.integer⟩,
  ⟨45,"ListingFeeAsset",none,31,.asset⟩,
  ⟨46,"ListingFeeAmount",none,35,.quantity⟩,
  ⟨47,"OutboundRoute",some 3,3,.name⟩,
  ⟨48,"NextOutboundNonce",some 3,14,.integer⟩,
  ⟨49,"OutboundSender",some 3,19,.account⟩,
  ⟨50,"OutboundRecipient",some 3,3,.name⟩,
  ⟨51,"OutboundAmount",some 3,35,.quantity⟩,
  ⟨52,"OutboundNonce",some 3,14,.integer⟩,
  ⟨53,"OutboundStatus",some 3,14,.integer⟩,
  ⟨54,"AssetListingPaid",some 3,35,.quantity⟩,
  ⟨57,"RouteLocalAsset",some 3,31,.asset⟩,
  ⟨59,"RouteVaultAccount",some 3,19,.account⟩]

def layout (a : CodeData.Field) : StateLayout.Field :=
  ⟨a.name,a.key.map (fun k => if k = 3 then .name else .asset),.scalar a.ty⟩

def typed (f : File) (a : CodeData.Field) :=
  layout a ∈ StateLayout.fields f.owner ∧
  CodeOrigin.schema f a.schema (if a.ty = .integer then 0 else CodeData.fieldType a.ty) ∧
  match a.key with
  | none => CodeBinding.stateKey f a.index = some a.name
  | some k => CodeOrigin.schema f k (if k = 3 then 12 else 8) ∧ CodeData.mapName f a.index a.name

instance (f : File) (a : CodeData.Field) : Decidable (typed f a) := by
  unfold typed
  cases a.key <;> infer_instance

def numbers : List (Nat × NumericScalar.Scalar) :=
  [(6,⟨.integer,0,0⟩),(16,⟨.integer,1,0⟩),(36,⟨.quantity,0,0⟩),(56,⟨.integer,28,0⟩)]

def constants : List (Nat × Nat) :=
  [(0,18446744073709551472),(1,1),(2,128),(8,144),(10,0),(20,256),(21,160),(29,4),
   (39,18446744073709551440),(41,288),(42,176),(55,136)]

def dataOK (f : File) :=
  (fields.all fun a => decide (typed f a)) &&
  ([3,14,19,31,35].all fun i => decide (CodeData.literal f i 0x010900 CodeBinding.schemaTag 0)) &&
  (numbers.all fun (i,v) => decide (CodeQuoteLiterals.numeric f i v)) &&
  (constants.all fun (i,v) => decide (CodeBinding.scalar f i = some v))

def errors : List (Nat × String) := [
  (1,"BridgeOwnerMismatch"),
  (2,"BridgeGuardianMismatch"),
  (3,"BridgeProofAuthorityMismatch"),
  (4,"RegistryDisabled"),
  (5,"InvalidRegistryEnabled"),
  (6,"AssetExists"),
  (7,"AssetMissing"),
  (8,"AssetOperatorMismatch"),
  (9,"AssetVaultMissing"),
  (10,"AssetVaultMismatch"),
  (11,"InvalidHomeDomain"),
  (12,"InvalidDecimals"),
  (13,"RouteExists"),
  (14,"RouteMissing"),
  (15,"RouteOwnerMismatch"),
  (16,"RouteDisabled"),
  (17,"RouteAssetMismatch"),
  (18,"RouteRemoteMismatch"),
  (19,"RouteLocalAssetMismatch"),
  (20,"RouteVaultMismatch"),
  (21,"RouteGovernanceMismatch"),
  (22,"GovernedRouteIsProofManaged"),
  (23,"InvalidRemoteDomain"),
  (24,"TransferExists"),
  (25,"TransferMissing"),
  (26,"InvalidAmount"),
  (27,"MessageConsumed"),
  (28,"SelfTransfer"),
  (29,"AssetPaused"),
  (30,"ReleaseExceedsLocked")]

def errorTable :=
  sized (identifier "SccpBridge::SccpBridgeError") ++
    sized (vector (errors.map (fun (k,s) => sized (identifier s) ++ sized (little 4 k))))

def declared (f : File) : Bool := Id.run do
  let some h := metadata f 11 | return false
  let some third := CodeHeader.skip 2 ⟨h.size - 8,h.raw >>> 64⟩ | return false
  let some (row,last) := CodeHeader.next third | return false
  return h.size ≥ 8 && part h.raw 0 8 == 3 && last.size == 0 && sameBytes row errorTable

def errorLiteral (f : File) :=
  Within f 5 ∧ kind f 5 = 0 ∧ size f 5 = 838 ∧
    part f.raw (start f 5) 7 = 0x46030000010900 ∧
    part f.raw (data f 5) 23 = 0x0055a5141a7f75af0051ea29ce670e185b00003054524e ∧
    part f.raw (data f 5 + 23) 8 = 798 ∧ part f.raw (data f 5 + 39) 1 = 2 ∧
    part f.raw (data f 5 + 31) 8 = (crc (contents f 5)).toNat ∧
    part f.raw (data f 5 + 838) 32 = read (PayloadHash.signing (payload f 5)) ∧
    contents f 5 = errorTable ∧ declared f = true

instance (f : File) : Decidable (errorLiteral f) := by
  unfold errorLiteral; infer_instance

end SoraSwap.CodeBridgeABI
