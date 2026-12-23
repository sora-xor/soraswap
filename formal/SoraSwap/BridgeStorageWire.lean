/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeStorageTrace
import SoraSwap.CodeC10Cells
import SoraSwap.CompactField

/-! A contract supplies a relative StatePath. The host scopes that path
to the contract address. Map suffixes use the full KRV1 key payload,
without its outer NoritoBytes TLV. Missing values use a null pointer. -/
namespace SoraSwap.BridgeStorageWire
open StateRoot (utf8 Bytes)
open StateCell (Codec)
open CodeC10Image (File)
open CodeC10Literals (mapName stateKey schema)
open AssetValues (Value)
open AssetABI (Kind)
open BridgeStorageTrace (Window)
open NoritoChecksum (little)
open CodeC10ChildRequest (equalBytes)

inductive Key where
  | scalar | route | message | assetKey | coin
  deriving DecidableEq

structure Scope where
  codec : Codec
  address : String
  route : String
  message : String
  assetKey : String
  coin : String

structure Field where
  literal : Nat
  name : String
  key : Key
  kind : Kind
  deriving DecidableEq

def Field.index (g : Scope) (f : Field) : Option Value :=
  match f.key with
  | .scalar => none
  | .route => some (.name g.route)
  | .message => some (.name g.message)
  | .assetKey => some (.name g.assetKey)
  | .coin => some (.asset g.coin)

def Field.slot (f : Field) : StateCell.Slot :=
  let k := match f.key with
    | .scalar => none
    | .coin => some Kind.asset
    | _ => some Kind.name
  ⟨⟨f.name,k,.scalar f.kind⟩,0,"",f.kind⟩

def reserve : Field := ⟨26,"AssetLockedTotal",.assetKey,.quantity⟩
def consumed : Field := ⟨31,"ConsumedInbound",.message,.integer⟩

def source : Nat → Option Field
  | 652 => some ⟨12,"BridgeProofAuthority",.scalar,.account⟩
  | 741 | 3756 => some ⟨2,"RouteAssetKey",.route,.name⟩
  | 759 => some ⟨19,"RouteOwner",.route,.account⟩
  | 1654 => some ⟨11,"RouteEnabled",.route,.integer⟩
  | 3902 => some ⟨45,"RouteLocalAsset",.route,.asset⟩
  | 3920 => some ⟨34,"ListingFeeAsset",.scalar,.asset⟩
  | 1098 => some ⟨24,"GuardianPausedAsset",.coin,.integer⟩
  | 1710 => some consumed
  | 4097 => some ⟨47,"RouteVaultAccount",.route,.account⟩
  | 4115 => some ⟨29,"TreasuryAccount",.scalar,.account⟩
  | 407 => some ⟨14,"RegisteredAsset",.assetKey,.asset⟩
  | 425 => some ⟨15,"AssetRegistrant",.assetKey,.account⟩
  | 1160 => some ⟨25,"AssetHomeDomain",.assetKey,.integer⟩
  | 1216 => some reserve
  | _ => none

def reads := [652,741,759,1654,741,759,3902,3920,1098,1710,741,759,3756,
  741,759,3902,3920,741,759,4097,4115,407,425,1160,1216]

def relative (g : Scope) (f : Field) : Option Bytes :=
  match f.index g with
  | none => some (utf8 f.name)
  | some v => do
    let payload ← StateCell.keyRecord g.codec v
    guard (payload.length ≤ 4096)
    return utf8 f.name ++ [47] ++ CanonicalRequest.hex payload

def physical (g : Scope) (path : Bytes) :=
  utf8 "sc/" ++ CanonicalRequest.hex (StateRoot.hash (utf8 g.address)).val ++ [47] ++ path

def address (g : Scope) (f : Field) := (relative g f).map (physical g)

def envelope (path : Bytes) :=
  let body := CompactField.pack path
  PointerEnvelope.wrap 9 (little 23 CodeBinding.pathTag ++ little 8 body.length ++
    NoritoChecksum.field body ++ [2] ++ body)

def points (w : Window) (path : Bytes) :=
  path.length < 16384 ∧ equalBytes w.input w.first (envelope path)

def returned (w : Window) : Option Bytes → Prop
  | none => w.result = 0
  | some raw => raw.length ≤ 512 * 1024 ∧ equalBytes w.output w.result (PointerEnvelope.wrap 9 raw)

instance (w path) : Decidable (points w path) := by unfold points; infer_instance
instance (w raw) : Decidable (returned w raw) := by cases raw <;> unfold returned <;> infer_instance

def stored (w : Window) (raw : Bytes) :=
  raw.length ≤ 512 * 1024 ∧ equalBytes w.input w.second (PointerEnvelope.wrap 9 raw)

instance (w raw) : Decidable (stored w raw) := by unfold stored; infer_instance

def declared (img : File) (f : Field) :=
  f.slot.field ∈ StateLayout.fields img.owner ∧
  (match f.key with
   | .scalar => stateKey img f.literal f.name
   | _ => mapName img f.literal f.name)

instance (img f) : Decidable (declared img f) := by
  unfold declared
  cases f.key <;> infer_instance

def layout (img : File) :=
  img.owner = "bridge.sccp_bridge" ∧
  schema img 1 12 ∧ schema img 8 0 ∧ schema img 13 7 ∧ schema img 23 8 ∧ schema img 27 2 ∧
  reads.all (fun pc => (source pc).any fun f => decide (declared img f)) = true

instance (img) : Decidable (layout img) := by unfold layout; infer_instance

variable {g : Scope} {f : Field} {img : File} {k : Bytes} {i : Nat}

theorem scoped_path (ok : address g f = some k) :
    StateCell.path g.codec g.address f.name (f.index g) = some k := by
  unfold address relative at ok
  cases h : f.index g with
  | none =>
    rw [h] at ok
    exact ok
  | some v =>
    rw [h] at ok
    simp only [bind,pure,Option.bind_eq_some_iff,Option.map_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨_,⟨raw,hit,_,_,rfl⟩,rfl⟩ := ok
    simp [StateCell.path,StateCell.base,hit,physical]

theorem known (ok : layout img) (hit : i ∈ reads) :
    ∃ field, source i = some field ∧ declared img field :=
  by simpa only [Option.any_eq_true,decide_eq_true_eq] using
    List.all_eq_true.mp ok.2.2.2.2.2.2 i hit

theorem order :
    BridgeStoragePlan.suffix 1616 =
      reads.map (fun i => (i,0x50)) ++ [(1782,0x1014d),(1795,0x10144),(1813,0x51),(1851,0x51)] := by
  decide +kernel

end SoraSwap.BridgeStorageWire
