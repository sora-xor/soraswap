/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeTrack
import SoraSwap.StateLayout

/-!
Resolve all indices used by the value recipes to named, typed fields.
Check both the Name payload used in a map path and the scalar path
literal. Verify the encoded zero used by absent quantity defaults.
-/
namespace SoraSwap.CodeData
open CodeBinding (Within kind start size data body keySize keyWord contents payload stateKey)
open CodeImage (File)
open CodeHeader (part)
open CodePolicy (Loaded)
open CodeRecipes (Job bridge hub market manager)
open AssetABI (Kind)

structure Field where
  index : Nat
  name : String
  key : Option Nat
  schema : Nat
  ty : Kind
  deriving DecidableEq

def fields (owner : String) : List Field :=
  if owner = bridge then
    [⟨45,"ListingFeeAsset",none,31,.asset⟩,
     ⟨57,"RouteLocalAsset",some 3,31,.asset⟩]
  else if owner = hub then
    [⟨30,"FeeReserveUsdt",none,3,.quantity⟩,
     ⟨31,"FeeReserveUsdc",none,3,.quantity⟩,
     ⟨32,"FeeReserveKusd",none,3,.quantity⟩]
  else if owner = market then
    [⟨13,"RedemptionOwner",some 1,3,.account⟩,
     ⟨14,"RedemptionShareAsset",some 1,15,.asset⟩,
     ⟨16,"RedemptionShares",some 1,17,.quantity⟩,
     ⟨24,"MarketShareAsset",some 1,15,.asset⟩,
     ⟨25,"MarketNavAsset",some 1,15,.asset⟩,
     ⟨30,"RedemptionMarket",some 1,1,.name⟩,
     ⟨31,"RedemptionPayout",some 1,17,.quantity⟩]
  else if owner = manager then
    [⟨13,"RequestVault",some 0,0,.name⟩,
     ⟨14,"RequestShares",some 0,15,.quantity⟩,
     ⟨16,"VaultUnderlyingAsset",some 0,17,.asset⟩,
     ⟨18,"VaultCustodyAccount",some 0,8,.account⟩,
     ⟨32,"VaultShareAsset",some 0,17,.asset⟩]
  else []

def zero (owner : String) :=
  if owner = market then some 23 else if owner = manager then some 24 else none

def fieldType : Kind → Nat
  | .quantity => 2
  | .account => 7
  | .asset => 8
  | .name => 12
  | _ => 256

def literal (f : File) (i tag schema flags : Nat) :=
  Within f i ∧ kind f i = 0 ∧ 40 ≤ size f i ∧ size f i ≤ 128 ∧
    part f.raw (start f i) 6 = tag ∧ part f.raw (start f i + 6) 1 = size f i ∧
    part f.raw (data f i) 23 = schema ∧ part f.raw (data f i + 23) 8 = size f i - 40 ∧
    part f.raw (data f i + 39) 1 = flags ∧
    part f.raw (data f i + 31) 8 = (NoritoChecksum.crc (contents f i)).toNat ∧
    part f.raw (data f i + size f i) 32 = NoritoChecksum.read (PayloadHash.signing (payload f i))

instance (f : File) (i t s b : Nat) : Decidable (literal f i t s b) := by
  unfold literal; infer_instance

def mapName (f : File) (i : Nat) (name : String) :=
  literal f i 0x010300 0xb9a55edcd76073bc675b9ed2f46b3ab700003054524e 2 ∧
    0 < keySize f i ∧ size f i = keySize f i + 41 ∧
    (CodeHeader.chars (keySize f i) (keyWord f i)).map String.ofList = some name

instance (f : File) (i : Nat) (s : String) : Decidable (mapName f i s) := by
  unfold mapName; infer_instance

def zeroPayload (f : File) (i : Nat) :=
  literal f i 0x011000 0xe34e2706ebf278b6e8e01cc8849976e400003054524e 0 ∧
    size f i = 45 ∧ part f.raw (body f i) 5 = 0

instance (f : File) (i : Nat) : Decidable (zeroPayload f i) := by
  unfold zeroPayload; infer_instance

def layout (a : Field) : StateLayout.Field :=
  ⟨a.name,a.key.map (fun _ => .name),.scalar a.ty⟩

def valid (f : File) (a : Field) :=
  layout a ∈ StateLayout.fields f.owner ∧
  CodeOrigin.schema f a.schema (fieldType a.ty) ∧
  match a.key with
  | none => stateKey f a.index = some a.name
  | some k => CodeOrigin.schema f k 12 ∧ mapName f a.index a.name

instance (f : File) (a : Field) : Decidable (valid f a) := by
  unfold valid
  cases a.key <;> infer_instance

def check (x : Loaded) :=
  let f := x.file
  ((fields f.owner).all fun a => decide (valid f a)) &&
    (match zero f.owner with | some i => decide (zeroPayload f i) | none => true)

structure All (files : List Loaded) : Prop where
  typed : ∀ x ∈ files, ∀ a ∈ fields x.file.owner, valid x.file a
  defaulted : ∀ x ∈ files, ∀ i, zero x.file.owner = some i → zeroPayload x.file i

theorem verified {files : List Loaded} (ok : files.all check = true) : All files := by
  simp only [List.all_eq_true,check,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨fun x mem => (ok x mem).1,?_⟩
  intro x mem i eq
  simpa [eq] using (ok x mem).2

end SoraSwap.CodeData
