/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeCoverBlocks
import SoraSwap.CodeRouteRecord

/-! The PolicyManager callable shapes, KSV1 leaves and exact abort ABI. -/
namespace SoraSwap.CodeCoverABI
open CodeImage (File)
open CodeRouteRecord (metadata sameBytes sized identifier vector callable)
open CodeBinding (Within kind size start data contents payload)
open CodeHeader (part)
open NoritoChecksum (little read crc)

def signatures (f : File) :=
  callable f ⟨1,48,0,1⟩ [] [[6]] &&
  callable f ⟨43,48,1,1⟩ [[5,0]] [[6]] &&
  callable f ⟨78,80,0,8⟩ [] [[1,7,0,0,0],[5,0],[5,0],[5,0],[5,0],[5,0],[5,0],[5,0]] &&
  callable f ⟨150,96,2,1⟩ [[5,0],[5,0]] [[6]] &&
  callable f ⟨511,80,1,1⟩ [[5,7]] [[6]] &&
  callable f ⟨605,80,1,1⟩ [[5,0]] [[6]] &&
  callable f ⟨679,128,7,1⟩ [[5,0],[5,0],[5,0],[5,0],[5,0],[5,2],[5,0]] [[6]] &&
  callable f ⟨889,96,3,1⟩ [[5,0],[5,0],[5,0]] [[6]] &&
  callable f ⟨1018,48,0,1⟩ [] [[5,2]] &&
  callable f ⟨1054,48,0,1⟩ [] [[6]] &&
  callable f ⟨1119,48,0,1⟩ [] [[6]] &&
  callable f ⟨1146,96,1,1⟩ [[5,0]] [[6]] &&
  callable f ⟨1252,96,1,1⟩ [[5,2]] [[6]] &&
  callable f ⟨1299,96,6,1⟩ [[5,8],[5,7],[5,7],[5,7],[5,0],[5,0]] [[6]] &&
  callable f ⟨1754,64,2,1⟩ [[5,0],[5,0]] [[6]] &&
  callable f ⟨1876,32,0,1⟩ [] [[5,0]] &&
  callable f ⟨1894,32,0,1⟩ [] [[5,0]] &&
  callable f ⟨1912,96,0,10⟩ [] [[1,9,0,0,0],[5,8],[5,7],[5,7],[5,0],[5,0],[5,0],[5,0],[5,0],[5,0]] &&
  callable f ⟨2002,64,3,1⟩ [[5,7],[5,7],[5,2]] [[6]] &&
  callable f ⟨2069,192,0,1⟩ [] [[6]] &&
  callable f ⟨2507,32,0,1⟩ [] [[5,0]] &&
  callable f ⟨2525,128,1,1⟩ [[5,0]] [[5,2]] &&
  callable f ⟨2808,80,1,3⟩ [[5,0]] [[1,2,0,0,0],[5,0],[5,0]] &&
  callable f ⟨2894,80,2,1⟩ [[5,0],[5,0]] [[5,3]] &&
  callable f ⟨3193,96,1,5⟩ [[5,0]] [[1,4,0,0,0],[5,1],[5,0],[5,0],[5,0]] &&
  callable f ⟨3390,112,1,6⟩ [[5,0]] [[1,5,0,0,0],[5,0],[5,0],[5,0],[5,0],[5,0]] &&
  callable f ⟨3631,144,1,13⟩ [[5,0]] [[1,12,0,0,0],[5,0],[5,1],[5,1],[5,2],[5,0],[5,0],[5,2],[5,2],[5,0],[5,0],[5,0],[5,2]] &&
  callable f ⟨4190,96,0,9⟩ [] [[1,8,0,0,0],[5,0],[5,0],[5,0],[5,0],[5,0],[5,0],[5,2],[5,0]] &&
  callable f ⟨4271,96,1,1⟩ [[5,0]] [[5,2]] &&
  callable f ⟨4419,176,5,1⟩ [[5,0],[5,1],[5,0],[5,0],[5,0]] [[6]] &&
  callable f ⟨5507,176,8,1⟩ [[5,1],[5,1],[5,2],[5,0],[5,0],[5,0],[5,2],[5,2]] [[5,0]] &&
  callable f ⟨6614,80,0,6⟩ [] [[1,5,0,0,0],[5,2],[5,2],[5,2],[5,2],[5,2]] &&
  callable f ⟨6690,48,1,1⟩ [[5,0]] [[6]] &&
  callable f ⟨6761,112,1,1⟩ [[5,0]] [[5,2]] &&
  callable f ⟨6971,112,5,1⟩ [[5,7],[5,0],[5,0],[5,0],[5,0]] [[6]] &&
  callable f ⟨7113,80,0,8⟩ [] [[1,7,0,0,0],[5,0],[5,0],[5,0],[5,0],[5,0],[5,0],[5,0]] &&
  callable f ⟨7185,96,2,1⟩ [[5,7],[5,2]] [[6]]

def fields : List CodeData.Field := [
  ⟨6,"CoverInitialized",none,4,.integer⟩,
  ⟨0,"CoverOwner",none,1,.account⟩,
  ⟨26,"CoverGuardian",none,1,.account⟩,
  ⟨27,"CoverAccount",none,1,.account⟩,
  ⟨46,"CoverSettlementAsset",none,47,.asset⟩,
  ⟨12,"CoverWithdrawalOnly",none,4,.integer⟩,
  ⟨25,"CoverOracleAuthority",none,1,.account⟩,
  ⟨51,"CoverDefaultRequiredObservations",none,4,.integer⟩,
  ⟨28,"CoverOracleStaleSlots",none,4,.integer⟩,
  ⟨16,"CoverReservedPayout",none,15,.quantity⟩,
  ⟨52,"CoverPremiumCollected",none,15,.quantity⟩,
  ⟨53,"CoverSettledPayouts",none,15,.quantity⟩,
  ⟨37,"CoverTermsConfigured",none,4,.integer⟩,
  ⟨30,"CoverMinPremiumRateBps",none,4,.integer⟩,
  ⟨31,"CoverMinTermSlots",none,4,.integer⟩,
  ⟨32,"CoverMaxTermSlots",none,4,.integer⟩,
  ⟨33,"CoverMinBreachDurationSlots",none,4,.integer⟩,
  ⟨34,"CoverMinRequiredObservations",none,4,.integer⟩,
  ⟨35,"CoverMinPayout",none,15,.quantity⟩,
  ⟨36,"CoverMinRangeWidthBps",none,4,.integer⟩,
  ⟨54,"CoverAutomationExecutor",none,1,.account⟩,
  ⟨7,"CoverObservationJobId",none,4,.integer⟩,
  ⟨8,"CoverAutomationCadence",none,4,.integer⟩,
  ⟨9,"CoverAutomationBacklogCap",none,4,.integer⟩,
  ⟨10,"CoverAutomationBacklog",none,4,.integer⟩,
  ⟨11,"CoverAutomationSafeMode",none,4,.integer⟩,
  ⟨41,"CoverLifecycleCadenceSlots",none,4,.integer⟩,
  ⟨42,"CoverLifecycleMaxItems",none,4,.integer⟩,
  ⟨43,"CoverLifecycleEnabled",none,4,.integer⟩,
  ⟨44,"CoverLifecycleNextSlot",none,4,.integer⟩,
  ⟨55,"CoverLifecycleCursor",none,4,.integer⟩,
  ⟨56,"CoverLifecycleLastSlot",none,4,.integer⟩,
  ⟨57,"CoverLifecycleLastProcessed",none,4,.integer⟩,
  ⟨58,"CoverNextPolicyId",none,4,.integer⟩,
  ⟨18,"CoverLivePolicyCount",none,4,.integer⟩,
  ⟨20,"CoverLivePolicyAt",some 4,4,.integer⟩,
  ⟨17,"CoverPolicyLiveIndex",some 4,4,.integer⟩,
  ⟨5,"CoverPolicyOwner",some 4,1,.account⟩,
  ⟨90,"CoverPolicyLowerBound",some 4,79,.decimal⟩,
  ⟨91,"CoverPolicyUpperBound",some 4,79,.decimal⟩,
  ⟨14,"CoverPolicyPayoutAmount",some 4,15,.quantity⟩,
  ⟨75,"CoverPolicyTermSlots",some 4,4,.integer⟩,
  ⟨85,"CoverPolicyBreachDurationSlots",some 4,4,.integer⟩,
  ⟨92,"CoverPolicyRequiredObservations",some 4,4,.integer⟩,
  ⟨93,"CoverPolicyCoveredNotional",some 4,15,.quantity⟩,
  ⟨94,"CoverPolicyPremiumPaid",some 4,15,.quantity⟩,
  ⟨22,"CoverPolicyStatus",some 4,4,.integer⟩,
  ⟨74,"CoverPolicyRegistrationSlot",some 4,4,.integer⟩,
  ⟨86,"CoverPolicyArmed",some 4,4,.integer⟩,
  ⟨81,"CoverPolicyBreachStartSlot",some 4,4,.integer⟩,
  ⟨95,"CoverPolicyBreachElapsedSlots",some 4,4,.integer⟩,
  ⟨76,"CoverPolicyObservationCount",some 4,4,.integer⟩,
  ⟨77,"CoverPolicyLastOracleSlot",some 4,4,.integer⟩,
  ⟨78,"CoverPolicyLastObservedPrice",some 4,79,.decimal⟩,
  ⟨80,"CoverPolicyLastAttestationHash",some 4,4,.integer⟩,
  ⟨70,"CoverPolicyClaimPayout",some 4,15,.quantity⟩,
  ⟨72,"CoverPolicyClaimableSlot",some 4,4,.integer⟩]

def layout (a : CodeData.Field) : StateLayout.Field :=
  ⟨a.name,a.key.map (fun _ => .integer),.scalar a.ty⟩

def typed (f : File) (a : CodeData.Field) :=
  layout a ∈ StateLayout.fields f.owner ∧
  CodeOrigin.schema f a.schema (if a.ty = .integer then 0 else if a.ty = .decimal then 1 else CodeData.fieldType a.ty) ∧
  match a.key with
  | none => CodeBinding.stateKey f a.index = some a.name
  | some k => CodeOrigin.schema f k 0 ∧ CodeData.mapName f a.index a.name

instance (f : File) (a : CodeData.Field) : Decidable (typed f a) := by
  unfold typed
  cases a.key <;> infer_instance

def numbers : List (Nat × NumericScalar.Scalar) :=
  [(19,⟨.integer,1,0⟩),(21,⟨.integer,0,0⟩),(23,⟨.quantity,0,0⟩),(29,⟨.integer,2,0⟩),
   (39,⟨.integer,10000,0⟩),(40,⟨.integer,64,0⟩),(49,⟨.integer,4,0⟩),(71,⟨.integer,3,0⟩),
   (73,⟨.integer,7200,0⟩),(83,⟨.decimal,0,0⟩),(84,⟨.integer,-1,0⟩),(100,⟨.decimal,10000,0⟩),
   (101,⟨.decimal,1,0⟩),(105,⟨.integer,28,0⟩)]

def constants : List (Nat × Nat) :=
  [(3,1),(13,7),(24,0),(38,128),
   (48,2),(50,3),(59,9),(60,18446744073709551424),
   (61,136),(62,144),(63,280),(64,152),
   (65,288),(66,160),(67,176),(68,304),
   (69,192),(82,4),(87,5),(88,18446744073709551472),
   (89,256),(96,12),(97,8),(98,18446744073709551440),
   (99,168),(102,296),(103,264),(104,272)]

def dataOK (f : File) :=
  (fields.all fun a => decide (typed f a)) &&
  ([1,4,15,47,79].all fun i => decide (CodeData.literal f i 0x010900 CodeBinding.schemaTag 0)) &&
  decide (CodeData.mapName f 45 "soraswap_cover_lifecycle_tick") &&
  (numbers.all fun (i,v) => decide (CodeQuoteLiterals.numeric f i v)) &&
  (constants.all fun (i,v) => decide (CodeBinding.scalar f i = some v))

def errors : List (Nat × String) := [
  (1,"OwnerMismatch"),
  (2,"GuardianMismatch"),
  (3,"WithdrawalOnly"),
  (4,"AutomationUnsafe"),
  (5,"InvalidBounds"),
  (6,"InvalidPayout"),
  (7,"InvalidNotional"),
  (8,"InvalidPremium"),
  (9,"InvalidTermSlots"),
  (10,"InvalidRequiredObservations"),
  (11,"OracleAuthorityMismatch"),
  (12,"InvalidOracleStaleSlots"),
  (13,"InvalidOracleSlot"),
  (14,"InvalidObservedPrice"),
  (15,"InvalidStatusFlags"),
  (16,"MissingAttestation"),
  (17,"OracleSlotReplay"),
  (18,"PolicyExists"),
  (19,"PolicyMissing"),
  (20,"PolicyOwnerMismatch"),
  (21,"PolicyNotActive"),
  (22,"PolicyNotClaimable"),
  (23,"PolicyAlreadyClaimed"),
  (24,"PolicyLive"),
  (25,"PolicyLimit"),
  (26,"InvalidJobId"),
  (27,"InvalidCadence"),
  (28,"InvalidBacklogCap"),
  (29,"InvalidBacklog"),
  (30,"InvalidSafeMode"),
  (31,"InvalidMaxItems"),
  (32,"InvalidEnabled"),
  (33,"InsufficientReserve"),
  (34,"IndexCorrupt"),
  (35,"InvalidAuthoritySeparation"),
  (36,"OracleStale"),
  (37,"ReserveInvariant"),
  (38,"InvalidBreachDuration"),
  (39,"TermsNotConfigured"),
  (40,"InvalidPolicyTerms"),
  (41,"ObservationNotAfterRegistration"),
  (42,"SelfTransfer"),
  (43,"RangeTooNarrow"),
  (44,"OracleStaleSlotsShrinkWhileLive"),
  (45,"ClaimWindowOpen")]

def errorTable :=
  sized (identifier "PolicyManager::PolicyManagerError") ++
    sized (vector (errors.map (fun (k,s) => sized (identifier s) ++ sized (little 4 k))))

def declared (f : File) : Bool := Id.run do
  let some h := metadata f 11 | return false
  let some rest := CodeHeader.skip 2 ⟨h.size - 8,h.raw >>> 64⟩ | return false
  let some (row,last) := CodeHeader.next rest | return false
  return h.size ≥ 8 && part h.raw 0 8 == 3 && last.size == 0 && sameBytes row errorTable

def errorLiteral (f : File) :=
  Within f 2 ∧ kind f 2 = 0 ∧ size f 2 = 1200 ∧
    part f.raw (start f 2) 7 = 0xb0040000010900 ∧
    part f.raw (data f 2) 23 = 0x0055a5141a7f75af0051ea29ce670e185b00003054524e ∧
    part f.raw (data f 2 + 23) 8 = 1160 ∧ part f.raw (data f 2 + 39) 1 = 2 ∧
    part f.raw (data f 2 + 31) 8 = (crc (contents f 2)).toNat ∧
    part f.raw (data f 2 + 1200) 32 = read (PayloadHash.signing (payload f 2)) ∧
    contents f 2 = errorTable ∧ declared f = true

instance (f : File) : Decidable (errorLiteral f) := by
  unfold errorLiteral; infer_instance

end SoraSwap.CodeCoverABI
