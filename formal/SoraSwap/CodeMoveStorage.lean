/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMoveAttribution
import SoraSwap.StateReading

/-!
Interpret the four storage selectors used in the helper bodies on a
snapshot of the staged store. A vault presence test reads no account
payload. A missing or malformed settlement asset cannot become asset 0.
-/
namespace SoraSwap.CodeMoveStorage
open CodeMoveSpec (Call Kind Host)
open StateCell (Codec path select decode)
open AssetValues (Value)
open CodeMoveBlocks (site)
open StateRoot (Bytes)

inductive Field where
  | cover | options | collateral | vault
  deriving DecidableEq, Repr

def Field.label : Field → String
  | .cover => "CoverSettlementAsset"
  | .options => "OptFactorySettlementAsset"
  | .collateral => "MarketCollateralAsset"
  | .vault => "MarketCollateralVault"

def Field.kind : Field → Kind
  | .cover => .cover
  | .options => .options
  | .collateral | .vault => .margin

def Field.key (field : Field) (market : String) : Option Value :=
  match field with
  | .cover | .options => none
  | _ => some (.name market)

def Field.index : Field → Nat
  | .cover => 46
  | .options => 50
  | .collateral => 33
  | .vault => 23

structure Snapshot where
  codec : Codec
  address : Kind → String
  db : StateJournal.Image
  resolve : String → Option Ledger.Asset
  convert : Int → Option Nat

def location (s : Snapshot) (f : Field) (m : String) :=
  path s.codec (s.address f.kind) f.label (f.key m)

def present (s : Snapshot) (f : Field) (m : String) :=
  ((location s f m).bind s.db).isSome

def read (s : Snapshot) (f : Field) (m : String) : Option Ledger.Asset := do
  let slot ← select (site f.kind).owner f.label (f.key m)
  let p ← location s f m
  let some (.asset text) ← decode s.codec slot (s.db p) | none
  s.resolve text

def host (s : Snapshot) : Host :=
  ⟨(read s .cover "").getD 0,(read s .options "").getD 0,present s .collateral,
    present s .vault,read s .collateral,s.convert⟩

variable {n : Nat} {s : Snapshot} {f : Field} {m : String} {a : Ledger.Asset} {c : Call n}

/-- Only reads required on the chosen path must be defined. An absent
map key is a valid observation. A failed path encoding is not. -/
def ready (s : Snapshot) (c : Call n) : Bool :=
  match c.kind with
  | .cover => c.source == c.destination || (read s .cover "").isSome
  | .options => c.quantity == 0 || c.source == c.destination || (read s .options "").isSome
  | .margin =>
    (location s .collateral c.market).isSome && (!present s .collateral c.market ||
      ((location s .vault c.market).isSome &&
        (!present s .vault c.market || (read s .collateral c.market).isSome)))
  | _ => true

theorem loaded (ok : read s f m = some a) :
    present s f m = true ∧
    ∃ slot p text xs x,
      select (site f.kind).owner f.label (f.key m) = some slot ∧
      location s f m = some p ∧
      s.db p = some (StateRecord.pack slot.field.shape.digest xs) ∧
      xs.length = slot.field.shape.fields.length ∧ xs[slot.index]? = some x ∧
      MixedAtom.Verified s.codec.profile s.codec.network (.asset text) x ∧
      s.resolve text = some a := by
  simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨slot,declared,p,whereAt,value,raw,hit⟩ := ok
  cases value with
  | none => contradiction
  | some value =>
    cases value <;> try contradiction
    case asset text =>
      obtain ⟨xs,x,pack,len,idx,_,atom⟩ := StateCell.projected raw
      exact ⟨by simp [present,whereAt,pack],slot,p,text,xs,x,declared,whereAt,pack,len,idx,atom,hit⟩

theorem market_injective {other : String} {p : Bytes} (indexed : f = .collateral ∨ f = .vault)
    (left : location s f m = some p) (right : location s f other = some p) : m = other := by
  have eq := StateCell.unique_path (k := .name m) (j := .name other)
    (address := s.address f.kind) (field := f.label) (c := s.codec) (raw := p) rfl
  have key (v : String) : f.key v = some (.name v) := by rcases indexed with rfl | rfl <;> rfl
  rw [location,key] at left right
  exact Value.name.inj (eq left right)

theorem selectors {file : CodeImage.File} (image : CodeMoveImage.Verified file f.kind) :
    match f with
    | .vault => CodeData.mapName file f.index f.label
    | _ => CodeData.valid file ⟨f.index,f.label,if f = .collateral then some 0 else none,
        f.index + 1,.asset⟩ := by
  have fields := image.reads
  cases f <;> simp only [Field.kind,CodeMoveImage.data,decide_eq_true_eq] at fields
  · exact fields
  · exact fields
  · exact fields.1
  · exact fields.2.1

end SoraSwap.CodeMoveStorage
