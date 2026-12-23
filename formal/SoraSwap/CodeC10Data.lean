/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Literals
import SoraSwap.CodeC10Policy
import SoraSwap.CodeData

/-!
Resolve all indices used by the value recipes to named, typed fields.
Check both the Name payload used in a map path and the scalar path
literal. Verify the encoded zero used by absent quantity defaults.
-/
namespace SoraSwap.CodeC10Data
open CodeC10Literals (literal size body mapName schema stateKey)
open CodeC10Image (File)
open CodeC10Header (part)
open CodeC10Policy (Loaded)
open CodeRecipes (bridge hub market manager)
open CodeData (Field layout fieldType)

def fields (owner : String) : List Field :=
  if owner = bridge then
    [⟨34,"ListingFeeAsset",none,23,.asset⟩,
     ⟨45,"RouteLocalAsset",some 1,23,.asset⟩]
  else if owner = hub then
    [⟨25,"FeeReserveUsdt",none,3,.quantity⟩,
     ⟨26,"FeeReserveUsdc",none,3,.quantity⟩,
     ⟨27,"FeeReserveKusd",none,3,.quantity⟩]
  else if owner = market then
    [⟨8,"RedemptionOwner",some 1,3,.account⟩,
     ⟨9,"RedemptionShareAsset",some 1,10,.asset⟩,
     ⟨11,"RedemptionShares",some 1,12,.quantity⟩,
     ⟨18,"MarketShareAsset",some 1,10,.asset⟩,
     ⟨19,"MarketNavAsset",some 1,10,.asset⟩,
     ⟨24,"RedemptionMarket",some 1,1,.name⟩,
     ⟨25,"RedemptionPayout",some 1,12,.quantity⟩]
  else if owner = manager then
    [⟨10,"RequestVault",some 0,0,.name⟩,
     ⟨11,"RequestShares",some 0,12,.quantity⟩,
     ⟨13,"VaultUnderlyingAsset",some 0,14,.asset⟩,
     ⟨15,"VaultCustodyAccount",some 0,5,.account⟩,
     ⟨27,"VaultShareAsset",some 0,14,.asset⟩]
  else []

def zero (owner : String) :=
  if owner = market then some 17 else if owner = manager then some 20 else none

def zeroPayload (f : File) (i : Nat) :=
  literal f i 0x011000 0xe34e2706ebf278b6e8e01cc8849976e400003054524e 0 ∧
    size f i = 45 ∧ part f.raw (body f i) 5 = 0

instance (f : File) (i : Nat) : Decidable (zeroPayload f i) := by
  unfold zeroPayload; infer_instance

def valid (f : File) (a : Field) :=
  layout a ∈ StateLayout.fields f.owner ∧
  schema f a.schema (fieldType a.ty) ∧
  match a.key with
  | none => stateKey f a.index a.name
  | some k => schema f k 12 ∧ mapName f a.index a.name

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

end SoraSwap.CodeC10Data
