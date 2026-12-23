/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeVaultBlocks
import SoraSwap.CodeRouteRecord

/-! The VaultManager callable shapes, KSV1 leaves and exact abort ABI. -/
namespace SoraSwap.CodeVaultABI
open CodeImage (File)
open CodeRouteRecord (metadata sameBytes sized identifier vector callable)
open CodeBinding (Within kind size start data contents payload)
open CodeHeader (part)
open NoritoChecksum (little read crc)


def signatures (f : File) :=
  callable f ⟨1,48,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨42,144,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨765,144,2,1⟩ [[5,6],[5,2]] [[6]] &&
  callable f ⟨1607,48,1,1⟩ [[5,6]] [[5,0]] &&
  callable f ⟨2197,128,3,1⟩ [[5,6],[5,6],[5,2]] [[6]]

def fields : List CodeData.Field := [
  ⟨1,"VaultOwner",some 0,8,.account⟩,
  ⟨7,"RequestOwner",some 0,8,.account⟩,
  ⟨9,"RequestStatus",some 0,10,.integer⟩,
  ⟨12,"RequestClaimSlot",some 0,10,.integer⟩,
  ⟨13,"RequestVault",some 0,0,.name⟩,
  ⟨14,"RequestShares",some 0,15,.quantity⟩,
  ⟨16,"VaultUnderlyingAsset",some 0,17,.asset⟩,
  ⟨18,"VaultCustodyAccount",some 0,8,.account⟩,
  ⟨19,"VaultPendingAssets",some 0,15,.quantity⟩,
  ⟨32,"VaultShareAsset",some 0,17,.asset⟩,
  ⟨33,"VaultTotalAssets",some 0,15,.quantity⟩,
  ⟨34,"VaultTotalShares",some 0,15,.quantity⟩,
  ⟨35,"NextRequestIndex",none,10,.integer⟩,
  ⟨39,"RequestByIndex",some 10,0,.name⟩,
  ⟨40,"VaultAsyncRedeem",some 0,10,.integer⟩,
  ⟨41,"VaultRedeemDelaySlots",some 0,10,.integer⟩]

def layout (a : CodeData.Field) : StateLayout.Field :=
  ⟨a.name,a.key.map (fun k => if k = 0 then .name else .integer),.scalar a.ty⟩

def typed (f : File) (a : CodeData.Field) :=
  layout a ∈ StateLayout.fields f.owner ∧
  CodeOrigin.schema f a.schema (if a.ty = .integer then 0 else CodeData.fieldType a.ty) ∧
  match a.key with
  | none => CodeBinding.stateKey f a.index = some a.name
  | some k => CodeOrigin.schema f k (if k = 0 then 12 else 0) ∧ CodeData.mapName f a.index a.name

instance (f : File) (a : CodeData.Field) : Decidable (typed f a) := by
  unfold typed
  cases a.key <;> infer_instance

def numbers : List (Nat × NumericScalar.Scalar) :=
  [(11,⟨.integer,1,0⟩),(20,⟨.integer,2,0⟩),(22,⟨.integer,0,0⟩),(23,⟨.integer,3,0⟩),
   (24,⟨.quantity,0,0⟩),(45,⟨.decimal,1,0⟩),(46,⟨.integer,28,0⟩)]

def constants : List (Nat × Nat) :=
  [(3,1),(4,18446744073709551472),(5,256),(6,128),(21,144),(31,136)]

def dataOK (f : File) :=
  (fields.all fun a => decide (typed f a)) &&
  ([0,8,10,15,17].all fun i => decide (CodeData.literal f i 0x010900 CodeBinding.schemaTag 0)) &&
  (numbers.all fun (i,v) => decide (CodeQuoteLiterals.numeric f i v)) &&
  (constants.all fun (i,v) => decide (CodeBinding.scalar f i = some v))

def errors : List (Nat × String) := [
  (1,"InvalidCadence"),
  (2,"InvalidMaxItems"),
  (3,"InvalidEnabledFlag"),
  (4,"VaultMissing"),
  (5,"VaultAlreadyExists"),
  (6,"InvalidStrategy"),
  (7,"InvalidAsyncFlag"),
  (8,"InvalidDeposit"),
  (12,"RequestAlreadyExists"),
  (13,"InvalidShares"),
  (15,"InsufficientShares"),
  (16,"RequestMissing"),
  (17,"RequestOwnerMismatch"),
  (18,"RequestNotOpen"),
  (19,"ClaimNotReady"),
  (20,"IncompleteVaultConfiguration"),
  (22,"ShareAssetAlreadyBound"),
  (23,"VaultOwnerMismatch"),
  (24,"InvalidRedeemDelay"),
  (25,"SelfTransfer"),
  (26,"ShareAssetIsUnderlying"),
  (27,"InvalidAssetPrecision")]

def errorTable :=
  sized (identifier "VaultManager::VaultError") ++
    sized (vector (errors.map (fun (k,s) => sized (identifier s) ++ sized (little 4 k))))

def declared (f : File) : Bool := Id.run do
  let some h := metadata f 11 | return false
  let some third := CodeHeader.skip 2 ⟨h.size - 8,h.raw >>> 64⟩ | return false
  let some (row,last) := CodeHeader.next third | return false
  return h.size ≥ 8 && part h.raw 0 8 == 3 && last.size == 0 && sameBytes row errorTable

def errorLiteral (f : File) :=
  Within f 2 ∧ kind f 2 = 0 ∧ size f 2 = 627 ∧
    part f.raw (start f 2) 7 = 0x73020000010900 ∧
    part f.raw (data f 2) 23 = 0x0055a5141a7f75af0051ea29ce670e185b00003054524e ∧
    part f.raw (data f 2 + 23) 8 = 587 ∧ part f.raw (data f 2 + 39) 1 = 2 ∧
    part f.raw (data f 2 + 31) 8 = (crc (contents f 2)).toNat ∧
    part f.raw (data f 2 + 627) 32 = read (PayloadHash.signing (payload f 2)) ∧
    contents f 2 = errorTable ∧ declared f = true

instance (f : File) : Decidable (errorLiteral f) := by
  unfold errorLiteral; infer_instance

end SoraSwap.CodeVaultABI
