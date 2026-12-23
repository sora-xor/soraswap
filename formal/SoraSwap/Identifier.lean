/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.IdSyntax
import SoraSwap.AssetAddress
import SoraSwap.I105Payload
import SoraSwap.AssetValues

/-! A canonical identifier recovers the exact literal and type checked at the public ABI. The configured chain discriminant is separate from the account's 50 bytes. -/
namespace SoraSwap.Identifier

open IdSyntax (Profile Name Label)
open SigningFiles (Bytes)
open I105.Projection (valid render parse)

inductive Kind where
  | name
  | domain
  | asset
  | account
  deriving DecidableEq, Repr

def Kind.abi : Kind → AssetABI.Kind
  | .name => .name
  | .domain => .domain
  | .asset => .asset
  | .account => .account

inductive Id where
  | name (s : String)
  | domain (label dataspace : String)
  | asset (uuidBytes : Bytes)
  | account (accountBytes : Bytes)
  deriving DecidableEq, Repr

def kind : Id → Kind
  | .name _ => .name
  | .domain .. => .domain
  | .asset _ => .asset
  | .account _ => .account

def text (chain : UInt16) : Id → String
  | .name s => s
  | .domain a b => IdSyntax.literal a b
  | .asset bs => AssetAddress.render bs
  | .account bs => render chain bs

def value (chain : UInt16) (x : Id) : AssetValues.Value :=
  let s := text chain x
  match kind x with
  | .name => .name s
  | .domain => .domain s
  | .asset => .asset s
  | .account => .account s

def Valid (p : Profile) : Id → Prop
  | .name s => Name p s
  | .domain a b => Label p a ∧ Label p b
  | .asset bs => AssetAddress.uuid bs
  | .account bs => valid bs = true

instance (p : Profile) (x : Id) : Decidable (Valid p x) := by
  cases x <;> unfold Valid <;> infer_instance

def candidate (chain : UInt16) (s : String) : Kind → Option Id
  | .name => some (.name s)
  | .domain => (IdSyntax.separate s).map (fun pair => .domain pair.1 pair.2)
  | .asset => (AssetAddress.parse s).map Id.asset
  | .account => (parse chain s).map Id.account

def read (p : Profile) (chain : UInt16) (k : Kind) (s : String) : Option Id := do
  let x ← candidate chain s k
  if Valid p x ∧ text chain x = s then some x else none

variable {p : Profile} {x y : Id} {d e : UInt16} {s : String} {k : Kind}

theorem types (d : UInt16) (x : Id) :
    (value d x).kind = (kind x).abi ∧ (value d x).text = text d x := by
  cases x <;> exact ⟨rfl,rfl⟩

theorem preserved {bs : Bytes} (ok : valid bs = true) (d : UInt16) :
    I105Payload.Projection.native d (text d (.account bs)) = some bs := by
  rw [I105Payload.native_eq]
  exact I105.round_trip d ok

theorem result (h : candidate d s k = some x) : kind x = k := by
  cases k with
  | name => cases h; rfl
  | domain | account | asset =>
    obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp h
    rfl

theorem recover (ok : Valid p x) (d : UInt16) :
    candidate d (text d x) (kind x) = some x := by
  cases x with
  | name => rfl
  | domain a b =>
    change Label p a ∧ Label p b at ok
    rw [kind,text,candidate,IdSyntax.parts ok.1 ok.2]; rfl
  | account bs => rw [kind,text,candidate,I105.round_trip _ ok]; rfl
  | asset bs => rw [kind,text,candidate,AssetAddress.roundtrip ok]; rfl

theorem exact : read p d k s = some x ↔ Valid p x ∧ kind x = k ∧ text d x = s := by
  constructor
  · intro yes
    obtain ⟨z,h,check⟩ := Option.bind_eq_some_iff.mp yes
    split at check
    · rename_i a
      cases check
      exact ⟨a.1,result h,a.2⟩
    · contradiction
  · rintro ⟨ok,rfl,rfl⟩
    rw [read,recover ok]
    exact ite_eq_left ⟨ok,rfl⟩

theorem canonical (ok : Valid p x) :
    AssetValues.parse (text d x) (kind x).abi = some (value d x) := by
  cases x <;> rfl

theorem account_chain {bs cs : Bytes} (ok : valid bs = true) :
    read p d .account (render e bs) = some (.account cs) ↔ d = e ∧ cs = bs := by
  rw [exact]
  change valid cs = true ∧ Kind.account = Kind.account ∧ render d cs = render e bs ↔ _
  rw [and_iff_right rfl,← I105.parse_iff,I105.parse_render_iff ok]

end SoraSwap.Identifier
