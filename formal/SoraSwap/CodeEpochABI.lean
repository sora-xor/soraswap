/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochBlocks
import SoraSwap.CodeC10Literals

/-! The EpochAuction callable shapes, KSV1 leaves and exact abort ABI. -/
namespace SoraSwap.CodeEpochABI
open CodeC10Image (File)
open CodeRouteRecord (sameBytes sized identifier vector)
open CodeC10Literals (metadata callable Within kind size start data contents payload)
open CodeC10Header (part)
open NoritoChecksum (little read crc)

def signatures (f : File) :=
  (metadata f 9).any (fun h => part h.raw 0 8 == 37) &&
  callable f ⟨1,48,0,1⟩ [] [[6]] &&
  callable f ⟨38,48,0,1⟩ [] [[6]] &&
  callable f ⟨69,64,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨124,48,0,1⟩ [] [[6]] &&
  callable f ⟨160,48,1,1⟩ [[5,8]] [[5,0]] &&
  callable f ⟨205,32,1,1⟩ [[5,0]] [[5,2]] &&
  callable f ⟨226,48,0,4⟩ [] [[1,3,0,0,0],[5,0],[5,0],[5,0]] &&
  callable f ⟨262,144,1,1⟩ [[5,6]] [[6]] &&
  callable f ⟨663,96,5,1⟩ [[5,6],[5,0],[5,0],[5,0],[5,2]] [[5,2]] &&
  callable f ⟨750,96,5,1⟩ [[5,0],[5,2],[5,2],[5,2],[5,0]] [[6]] &&
  callable f ⟨833,48,0,1⟩ [] [[6]] &&
  callable f ⟨851,304,1,1⟩ [[5,0]] [[6]] &&
  callable f ⟨1521,16,0,1⟩ [] [[5,6]] &&
  callable f ⟨1530,128,7,1⟩ [[5,0],[5,0],[5,0],[5,0],[5,0],[5,0],[5,0]] [[6]] &&
  callable f ⟨1967,64,2,1⟩ [[5,6],[5,0]] [[5,0]] &&
  callable f ⟨2103,48,0,1⟩ [] [[6]] &&
  callable f ⟨2167,112,0,12⟩ [] [[1,11,0,0,0],[5,0],[5,0],[5,0],[5,0],[5,0],[5,0],[5,0],[5,0],[5,0],[5,2],[5,0]] &&
  callable f ⟨2275,48,1,1⟩ [[5,0]] [[5,0]] &&
  callable f ⟨2352,48,0,1⟩ [] [[6]] &&
  callable f ⟨2379,64,4,1⟩ [[5,2],[5,2],[5,2],[5,0]] [[5,2]] &&
  callable f ⟨2426,80,4,1⟩ [[5,8],[5,8],[5,7],[5,7]] [[6]] &&
  callable f ⟨2761,80,3,1⟩ [[5,0],[5,0],[5,0]] [[5,2]] &&
  callable f ⟨2824,32,0,1⟩ [] [[5,0]] &&
  callable f ⟨2842,80,4,1⟩ [[5,7],[5,7],[5,8],[5,2]] [[6]] &&
  callable f ⟨2910,64,0,1⟩ [] [[6]] &&
  callable f ⟨2986,48,1,1⟩ [[5,6]] [[5,2]] &&
  callable f ⟨3041,80,1,1⟩ [[5,6]] [[5,0]] &&
  callable f ⟨3104,80,1,1⟩ [[5,6]] [[5,7]] &&
  callable f ⟨3169,144,1,10⟩ [[5,6]] [[1,9,0,0,0],[5,0],[5,0],[5,0],[5,2],[5,0],[5,0],[5,2],[5,2],[5,2]] &&
  callable f ⟨3555,64,0,1⟩ [] [[6]] &&
  callable f ⟨3727,32,2,1⟩ [[5,2],[5,2]] [[5,2]] &&
  callable f ⟨3763,80,3,1⟩ [[5,2],[5,0],[5,0]] [[5,2]] &&
  callable f ⟨3818,304,1,1⟩ [[5,6]] [[5,2]] &&
  callable f ⟨5003,176,4,1⟩ [[5,6],[5,0],[5,2],[5,0]] [[6]] &&
  callable f ⟨5600,32,1,1⟩ [[5,0]] [[5,1]] &&
  callable f ⟨5624,192,3,4⟩ [[5,0],[5,0],[5,0]] [[1,3,0,0,0],[5,2],[5,2],[5,2]] &&
  callable f ⟨5972,48,2,1⟩ [[5,2],[5,2]] [[5,2]]

def fields : List CodeData.Field := [
  ⟨15,"AuctionInitialized",none,1,.integer⟩,
  ⟨10,"AuctionOwner",none,11,.account⟩,
  ⟨61,"AuctionGuardian",none,11,.account⟩,
  ⟨28,"AuctionContractId",none,11,.account⟩,
  ⟨16,"AuctionContractBound",none,1,.integer⟩,
  ⟨5,"AuctionPaused",none,1,.integer⟩,
  ⟨33,"AuctionBaseAsset",none,30,.asset⟩,
  ⟨29,"AuctionQuoteAsset",none,30,.asset⟩,
  ⟨46,"EpochId",none,1,.integer⟩,
  ⟨57,"EpochStartSlot",none,1,.integer⟩,
  ⟨19,"EpochEndSlot",none,1,.integer⟩,
  ⟨58,"EpochLowerTick",none,1,.integer⟩,
  ⟨44,"EpochUpperTick",none,1,.integer⟩,
  ⟨54,"EpochTickStep",none,1,.integer⟩,
  ⟨59,"EpochMaxOrders",none,1,.integer⟩,
  ⟨0,"EpochStatus",none,1,.integer⟩,
  ⟨25,"EpochOrderCount",none,1,.integer⟩,
  ⟨37,"EpochClearingBase",none,27,.quantity⟩,
  ⟨36,"EpochClearingTick",none,1,.integer⟩,
  ⟨38,"EpochBidBaseAtClearing",none,27,.quantity⟩,
  ⟨39,"EpochAskBaseAtClearing",none,27,.quantity⟩,
  ⟨40,"EpochLastCloseSlot",none,1,.integer⟩,
  ⟨43,"EpochSweepTick",none,1,.integer⟩,
  ⟨48,"EpochSweepFirstBest",none,1,.integer⟩,
  ⟨49,"EpochSweepLastBest",none,1,.integer⟩,
  ⟨50,"EpochSweepBase",none,27,.quantity⟩,
  ⟨51,"EpochSweepImbalance",none,27,.quantity⟩,
  ⟨52,"EpochSweepBid",none,27,.quantity⟩,
  ⟨53,"EpochSweepAsk",none,27,.quantity⟩,
  ⟨63,"EpochStatusById",some 1,1,.integer⟩,
  ⟨68,"EpochClearingTickById",some 1,1,.integer⟩,
  ⟨69,"EpochClearingBaseById",some 1,27,.quantity⟩,
  ⟨70,"EpochBidBaseAtClearingById",some 1,27,.quantity⟩,
  ⟨71,"EpochAskBaseAtClearingById",some 1,27,.quantity⟩,
  ⟨47,"EpochFirstOrderIndexById",some 1,1,.integer⟩,
  ⟨45,"NextOrderIndex",none,1,.integer⟩,
  ⟨22,"EpochFreeSlotCount",none,1,.integer⟩,
  ⟨24,"EpochFreeSlot",some 1,1,.integer⟩,
  ⟨73,"OrderByIndex",some 1,7,.name⟩,
  ⟨23,"OrderSlot",some 7,1,.integer⟩,
  ⟨8,"OrderOwner",some 7,11,.account⟩,
  ⟨9,"OrderEpoch",some 7,1,.integer⟩,
  ⟨20,"OrderSide",some 7,1,.integer⟩,
  ⟨64,"OrderAmount",some 7,27,.quantity⟩,
  ⟨60,"OrderLimitTick",some 7,1,.integer⟩,
  ⟨18,"OrderStatus",some 7,1,.integer⟩,
  ⟨65,"OrderBaseOut",some 7,27,.quantity⟩,
  ⟨66,"OrderQuoteOut",some 7,27,.quantity⟩,
  ⟨32,"OrderBaseRefund",some 7,27,.quantity⟩,
  ⟨26,"OrderQuoteRefund",some 7,27,.quantity⟩]

def layout (a : CodeData.Field) : StateLayout.Field :=
  ⟨a.name,a.key.map (fun k => if k = 7 then .name else .integer),.scalar a.ty⟩

def typed (f : File) (a : CodeData.Field) :=
  layout a ∈ StateLayout.fields f.owner ∧
  CodeC10Literals.schema f a.schema (if a.ty = .integer then 0 else CodeData.fieldType a.ty) ∧
  match a.key with
  | none => CodeC10Literals.stateKey f a.index a.name
  | some k => CodeC10Literals.schema f k (if k = 7 then 12 else 0) ∧ CodeC10Literals.mapName f a.index a.name

instance (f : File) (a : CodeData.Field) : Decidable (typed f a) := by
  unfold typed
  cases a.key <;> infer_instance

/-- The eleventh CNTR field declares the ordered durable-state schema.
A scalar has one type byte. A map has tag 16 and two sized scalar trees. -/
def descriptor (a : CodeData.Field) :=
  let leaf (tag : Nat) := little 8 1 ++ [tag.toUInt8]
  let value := leaf (if a.ty = .integer then 0 else CodeData.fieldType a.ty)
  let ty := match a.key with
    | none => value
    | some k => little 8 21 ++ [16] ++ sized (leaf (if k = 7 then 12 else 0)) ++ sized value
  sized (identifier a.name) ++ sized ty

def stateTable (f : File) :=
  (metadata f 10).any fun h => sameBytes h (vector (fields.map descriptor))

def numbers : List (Nat × NumericScalar.Scalar) :=
  [(2,⟨.integer,1,0⟩),(6,⟨.integer,0,0⟩),(12,⟨.integer,28,0⟩),(13,⟨.quantity,1,28⟩),
   (14,⟨.decimal,1,0⟩),(21,⟨.integer,2,0⟩),(34,⟨.quantity,0,0⟩),(55,⟨.integer,64,0⟩),
   (72,⟨.integer,3,0⟩),(74,⟨.decimal,1000000,0⟩)]

def constants : List (Nat × Nat) :=
  [(4,1),(17,3),(31,4),(35,2),(41,0),(42,5),(62,11),(67,9)]

def schemas : List Nat := [1,7,11,27,30]

def indices : List Nat :=
  fields.map CodeData.Field.index ++ schemas ++ numbers.map Prod.fst ++
    constants.map Prod.fst ++ [3,56]

set_option maxHeartbeats 2000000 in
theorem coverage :
    fields.map layout = StateLayout.fields CodeEpochBlocks.owner ∧
    indices.length = 75 ∧ indices.Nodup ∧ (List.range 75).all (indices.contains ·) = true := by
  decide +kernel

def dataOK (f : File) :=
  CodeC10Literals.count f == 75 && stateTable f &&
  (fields.all fun a => decide (typed f a)) &&
  (schemas.all fun i => decide (CodeC10Literals.literal f i 0x010900 CodeBinding.schemaTag 0)) &&
  decide (CodeC10Literals.mapName f 56 "soraswap_epoch_auction_close") &&
  (numbers.all fun (i,v) => decide (CodeC10Literals.numeric f i v)) &&
  (constants.all fun (i,v) => decide (CodeC10Literals.scalar f i = some v))

def errors : List (Nat × String) := [
  (1,"IdenticalAssets"),
  (2,"AuctionOwnerMismatch"),
  (3,"AuctionGuardianMismatch"),
  (4,"AuctionPaused"),
  (5,"InvalidPaused"),
  (6,"EpochActive"),
  (7,"EpochNotActive"),
  (8,"EpochNotClosed"),
  (9,"EpochNotStarted"),
  (10,"EpochClosed"),
  (11,"StaleEpoch"),
  (12,"InvalidStartSlot"),
  (13,"InvalidEndSlot"),
  (14,"InvalidLowerTick"),
  (15,"InvalidUpperTick"),
  (16,"InvalidTickStep"),
  (17,"TooManyTicks"),
  (18,"InvalidMaxOrders"),
  (19,"EpochOrderCap"),
  (20,"InvalidSide"),
  (21,"InvalidAmount"),
  (22,"InvalidLimitTick"),
  (23,"OrderExists"),
  (24,"OrderMissing"),
  (25,"OrderOwnerMismatch"),
  (26,"OrderNotActive"),
  (27,"OrderSettled"),
  (28,"OrderIndexCorrupt"),
  (29,"EpochAccountingInvariant"),
  (30,"CustodyAccountIsOwner"),
  (31,"StaleStartSlot"),
  (32,"MisalignedTickGrid"),
  (33,"LimitTickOutsideGrid"),
  (34,"LimitTickMisaligned"),
  (35,"AssetDefinitionMissing"),
  (36,"SelfTransfer")]

def errorTable :=
  sized (identifier "EpochAuction::EpochAuctionError") ++
    sized (vector (errors.map (fun (k,s) => sized (identifier s) ++ sized (little 4 k))))

def declared (f : File) : Bool := Id.run do
  let some h := metadata f 11 | return false
  let some (row,rest) := CodeC10Header.next ⟨h.size - 8,h.raw >>> 64⟩ | return false
  let some last := CodeC10Header.skip 2 rest | return false
  return h.size ≥ 8 && part h.raw 0 8 == 3 && last.size == 0 && sameBytes row errorTable

def errorLiteral (f : File) :=
  Within f 3 ∧ kind f 3 = 0 ∧ size f 3 = 922 ∧
    part f.raw (start f 3) 7 = 0x9a030000010900 ∧
    part f.raw (data f 3) 23 = 0x0055a5141a7f75af0051ea29ce670e185b00003054524e ∧
    part f.raw (data f 3 + 23) 8 = 882 ∧ part f.raw (data f 3 + 39) 1 = 2 ∧
    part f.raw (data f 3 + 31) 8 = (crc (contents f 3)).toNat ∧
    part f.raw (data f 3 + 922) 32 = read (PayloadHash.signing (payload f 3)) ∧
    contents f 3 = errorTable ∧ declared f = true

instance (f : File) : Decidable (errorLiteral f) := by
  unfold errorLiteral; infer_instance

end SoraSwap.CodeEpochABI
