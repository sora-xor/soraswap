/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeReferralBlocks
import SoraSwap.CodeRouteRecord

/-! The ReferralRegistry callable shapes, KSV1 leaves and exact abort ABI. -/
namespace SoraSwap.CodeReferralABI
open CodeImage (File)
open CodeRouteRecord (metadata sameBytes sized identifier vector callable)
open CodeBinding (Within kind size start data contents payload)
open CodeHeader (part)
open NoritoChecksum (little read crc)

def signatures (f : File) :=
  callable f ⟨1,128,2,1⟩ [[5,6],[5,2]] [[6]] &&
  callable f ⟨216,64,2,1⟩ [[5,6],[5,2]] [[6]] &&
  callable f ⟨373,48,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨408,80,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨473,96,2,1⟩ [[5,6],[5,6]] [[6]] &&
  callable f ⟨578,128,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨904,96,5,1⟩ [[5,8],[5,7],[5,2],[5,0],[5,0]] [[6]] &&
  callable f ⟨1037,48,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨1126,16,0,1⟩ [] [[5,0]] &&
  callable f ⟨1135,192,1,14⟩ [[5,6]] [[1,13,0,0,0],[5,0],[5,2],[5,0],[5,0],[5,2],[5,2],[5,2],[5,0],[5,0],[5,2],[5,2],[5,2],[5,0]] &&
  callable f ⟨1649,80,4,1⟩ [[5,7],[5,7],[5,8],[5,2]] [[6]] &&
  callable f ⟨1718,64,0,6⟩ [] [[1,5,0,0,0],[5,8],[5,7],[5,2],[5,0],[5,0]]

def fields : List CodeData.Field := [
  ⟨3,"RewardAsset",none,4,.asset⟩,
  ⟨6,"Treasury",none,7,.account⟩,
  ⟨21,"ClaimThreshold",none,18,.quantity⟩,
  ⟨11,"DirectShareBps",none,12,.integer⟩,
  ⟨27,"ParentShareBps",none,12,.integer⟩,
  ⟨20,"MemberOwner",some 9,7,.account⟩,
  ⟨10,"ParentMember",some 9,9,.name⟩,
  ⟨17,"Accrued",some 9,18,.quantity⟩,
  ⟨19,"TotalAccrued",some 9,18,.quantity⟩,
  ⟨22,"TotalClaimed",some 9,18,.quantity⟩,
  ⟨23,"ClaimCount",some 9,12,.integer⟩]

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
  [(1,⟨.quantity,0,0⟩),(5,⟨.decimal,1,0⟩),(13,⟨.decimal,10000,0⟩),
   (16,⟨.integer,28,0⟩),(24,⟨.integer,1,0⟩),(25,⟨.integer,0,0⟩),
   (26,⟨.integer,10000,0⟩)]

def constants : List (Nat × Nat) :=
  [(0,1),(8,4),(14,2),(15,128),(28,18446744073709551424),
   (29,256),(30,304),(31,176),(32,13),(33,192),(34,5)]

def dataOK (f : File) :=
  (fields.all fun a => decide (typed f a)) &&
  ([4,7,9,12,18].all fun i => decide (CodeData.literal f i 0x010900 CodeBinding.schemaTag 0)) &&
  (numbers.all fun (i,v) => decide (CodeQuoteLiterals.numeric f i v)) &&
  (constants.all fun (i,v) => decide (CodeBinding.scalar f i = some v))

def errors : List (Nat × String) := [
  (1,"InvalidClaimThreshold"),
  (2,"InvalidDirectShare"),
  (3,"InvalidParentShare"),
  (4,"InvalidShareSum"),
  (5,"MemberMissing"),
  (6,"MemberAlreadyExists"),
  (7,"InvalidParentMember"),
  (8,"InvalidAccrualAmount"),
  (9,"ClaimantMismatch"),
  (10,"NothingAccrued"),
  (11,"BelowClaimThreshold"),
  (12,"RewardAssetMissing"),
  (13,"InvalidRewardPrecision"),
  (14,"SelfTransfer")]

def errorTable :=
  sized (identifier "ReferralRegistry::ReferralError") ++
    sized (vector (errors.map (fun (k,s) => sized (identifier s) ++ sized (little 4 k))))

def declared (f : File) : Bool := Id.run do
  let some h := metadata f 11 | return false
  let some rest := CodeHeader.skip 2 ⟨h.size - 8,h.raw >>> 64⟩ | return false
  let some (row,last) := CodeHeader.next rest | return false
  return h.size ≥ 8 && part h.raw 0 8 == 3 && last.size == 0 && sameBytes row errorTable

def errorLiteral (f : File) :=
  Within f 2 ∧ kind f 2 = 0 ∧ size f 2 = 439 ∧
    part f.raw (start f 2) 7 = 0xb7010000010900 ∧
    part f.raw (data f 2) 23 = 0x0055a5141a7f75af0051ea29ce670e185b00003054524e ∧
    part f.raw (data f 2 + 23) 8 = 399 ∧ part f.raw (data f 2 + 39) 1 = 2 ∧
    part f.raw (data f 2 + 31) 8 = (crc (contents f 2)).toNat ∧
    part f.raw (data f 2 + 439) 32 = read (PayloadHash.signing (payload f 2)) ∧
    contents f 2 = errorTable ∧ declared f = true

instance (f : File) : Decidable (errorLiteral f) := by
  unfold errorLiteral; infer_instance

end SoraSwap.CodeReferralABI
