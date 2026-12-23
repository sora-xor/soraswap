/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSeedBlocks
import SoraSwap.CodeRouteRecord

/-! The LaunchpadLiquidityExecutor callable shapes, KSV1 leaves and exact abort ABI. -/
namespace SoraSwap.CodeSeedABI
open CodeImage (File)
open CodeRouteRecord (metadata sameBytes sized identifier vector callable)
open CodeBinding (Within kind size start data contents payload)
open CodeHeader (part)
open NoritoChecksum (little read crc)

def signatures (f : File) :=
  callable f ⟨1,48,0,1⟩ [] [[6]] &&
  callable f ⟨43,16,0,1⟩ [] [[5,7]] &&
  callable f ⟨53,96,0,9⟩ [] [[1,8,0,0,0],[5,13],[5,8],[5,8],[5,7],[5,7],[5,7],[5,7],[5,0]] &&
  callable f ⟨134,96,5,1⟩ [[5,13],[5,8],[5,8],[5,7],[5,7]] [[6]] &&
  callable f ⟨394,64,0,6⟩ [] [[1,5,0,0,0],[5,0],[5,2],[5,2],[5,2],[5,0]] &&
  callable f ⟨448,32,0,1⟩ [] [[5,0]] &&
  callable f ⟨466,64,4,1⟩ [[5,7],[5,7],[5,8],[5,2]] [[6]] &&
  callable f ⟨531,32,0,1⟩ [] [[5,0]] &&
  callable f ⟨549,128,2,1⟩ [[5,2],[5,2]] [[5,2]] &&
  callable f ⟨809,96,2,1⟩ [[5,5],[5,3]] [[6]] &&
  callable f ⟨907,80,1,1⟩ [[5,0]] [[6]]

def fields : List CodeData.Field := [
  ⟨16,"ExecutorInitialized",none,13,.integer⟩,
  ⟨0,"ExecutorOwner",none,1,.account⟩,
  ⟨9,"ExecutorGuardian",none,1,.account⟩,
  ⟨12,"ExecutorPaused",none,13,.integer⟩,
  ⟨6,"BaseAsset",none,7,.asset⟩,
  ⟨8,"QuoteAsset",none,7,.asset⟩,
  ⟨10,"ExecutorContractAccount",none,1,.account⟩,
  ⟨11,"SaleFactoryContractAccount",none,1,.account⟩,
  ⟨18,"SeedCount",none,13,.integer⟩,
  ⟨21,"TotalBaseAmount",none,20,.quantity⟩,
  ⟨22,"TotalQuoteAmount",none,20,.quantity⟩,
  ⟨23,"TotalShares",none,20,.quantity⟩,
  ⟨24,"LastSeedSlot",none,13,.integer⟩]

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
  [(15,⟨.integer,1,0⟩),(17,⟨.integer,0,0⟩),(19,⟨.quantity,0,0⟩)]

def constants : List (Nat × Nat) :=
  [(3,1),(14,8),(25,5),(26,4),
   (28,2),(29,128),(30,0)]

def importsOK (f : File) : Bool := Id.run do
  let some seed := CodeBinding.decode f 27 | return false
  let some account := CodeBinding.decode f 33 | return false
  return seed.hash == account.hash && seed.index == 5 && account.index == 1

def dataOK (f : File) :=
  (fields.all fun a => decide (typed f a)) &&
  ([1,5,7,13,20].all fun i => decide (CodeData.literal f i 0x010900 CodeBinding.schemaTag 0)) &&
  decide (CodeBinding.stateKey f 4 = some "PoolContract" ∧ CodeOrigin.schema f 5 6) &&
  decide (CodeData.mapName f 31 "name" ∧ CodeData.mapName f 32 "CanTransferAsset" ∧
    CodeData.mapName f 34 "invalid") &&
  importsOK f &&
  (numbers.all fun (i,v) => decide (CodeQuoteLiterals.numeric f i v)) &&
  (constants.all fun (i,v) => decide (CodeBinding.scalar f i = some v))

def errors : List (Nat × String) := [
  (1,"IdenticalAssets"),
  (2,"InvalidAuthoritySeparation"),
  (3,"ExecutorOwnerMismatch"),
  (4,"ExecutorGuardianMismatch"),
  (5,"ExecutorPaused"),
  (6,"InvalidPaused"),
  (7,"SaleFactoryMismatch"),
  (8,"ZeroLiquidity"),
  (9,"PoolSeedFailed"),
  (10,"InvalidTransferPermission")]

def errorTable :=
  sized (identifier "LaunchpadLiquidityExecutor::LaunchpadLiquidityExecutorError") ++
    sized (vector (errors.map (fun (k,s) => sized (identifier s) ++ sized (little 4 k))))

def declared (f : File) : Bool := Id.run do
  let some h := metadata f 11 | return false
  let some (row,rest) := CodeHeader.next ⟨h.size - 8,h.raw >>> 64⟩ | return false
  let some last := CodeHeader.skip 2 rest | return false
  return h.size ≥ 8 && part h.raw 0 8 == 3 && last.size == 0 && sameBytes row errorTable

def errorLiteral (f : File) :=
  Within f 2 ∧ kind f 2 = 0 ∧ size f 2 = 375 ∧
    part f.raw (start f 2) 7 = 0x77010000010900 ∧
    part f.raw (data f 2) 23 = 0x0055a5141a7f75af0051ea29ce670e185b00003054524e ∧
    part f.raw (data f 2 + 23) 8 = 335 ∧ part f.raw (data f 2 + 39) 1 = 2 ∧
    part f.raw (data f 2 + 31) 8 = (crc (contents f 2)).toNat ∧
    part f.raw (data f 2 + 375) 32 = read (PayloadHash.signing (payload f 2)) ∧
    contents f 2 = errorTable ∧ declared f = true

instance (f : File) : Decidable (errorLiteral f) := by
  unfold errorLiteral; infer_instance

end SoraSwap.CodeSeedABI
