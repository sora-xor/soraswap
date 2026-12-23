/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetValues

/-!
Instantiate an independent instruction template using the selected
account, approved configuration and typed, signed arguments. A fixed
value can encode a quoted execution result and must be trusted as such.
Parameter references have no fallback if a lookup or type check fails.
-/
namespace SoraSwap.AssetInstruction
open AssetValues (Values Value)

/-- Independently supplied deployment and configuration for the review interval.
    Resolve imports relative to a caller instance, even when two deployments
    use the same contract source. Missing entries carry no default value. -/
structure Instances (n : Nat) where
  imported : String → String → Option String
  accountAt : String → String → Option (Fin n)
  assetAt : String → String → Option Ledger.Asset
  subject : String → Option (Fin n)
  mapAt : String → String → Value → Option (Option Value)
  observed : AssetIntent.Ticket → String → String → Nat → Option Value
  scale : Ledger.Asset → Nat
  /-- The map cell at the source read for the indexed payment, including
      changes made by earlier invocations and by prior loop iterations. -/
  amountAt : AssetIntent.Ticket → String → String → Value → Nat → Option (Option Value)

structure Resolution (n : Nat) where
  account : String → Option (Fin n)
  asset : String → Option Ledger.Asset
  storage : Instances n

inductive Account (n : Nat)
  | fixed (index : Fin n)
  | authority
  | param (key : String)
  deriving DecidableEq

inductive Asset where
  | fixed (id : Ledger.Asset)
  | param (key : String)
  deriving DecidableEq

inductive Amount where
  | quoted (units : Nat)
  | param (key : String)
  deriving DecidableEq

inductive Instruction (n : Nat)
  | register (coin : Asset)
  | transfer (coin : Asset) (source destination : Account n) (amount : Amount)
  | mint (coin : Asset) (destination : Account n) (amount : Amount)
  | burn (coin : Asset) (source : Account n) (amount : Amount)
  deriving DecidableEq

variable {n : Nat} {ρ : Resolution n} {actor : String} {args : Values}

def Account.get (ρ : Resolution n) (actor : String) (args : Values) : Account n → Option (Fin n)
  | .fixed i => some i
  | .authority => ρ.account actor
  | .param key => match args.lookup key with
    | some (.account text) => ρ.account text
    | _ => none

def Asset.get (ρ : Resolution n) (args : Values) : Asset → Option Ledger.Asset
  | .fixed a => some a
  | .param key => match args.lookup key with
    | some (.asset text) => ρ.asset text
    | _ => none

def Amount.get (args : Values) : Amount → Option Nat
  | .quoted q => some q
  | .param key => match args.lookup key with
    | some (.quantity q) => some q
    | _ => none

def issue (ρ : Resolution n) (actor : String) (args : Values) : Instruction n → Option (Ledger.Op n)
  | .register a => do return ⟨← a.get ρ args,.registerOnce⟩
  | .transfer a i j q => do
    let coin ← a.get ρ args
    let src ← i.get ρ actor args
    let dst ← j.get ρ actor args
    let amount ← q.get args
    return ⟨coin,.transfer src dst amount⟩
  | .mint a j q => do
    let coin ← a.get ρ args
    let dst ← j.get ρ actor args
    let amount ← q.get args
    return ⟨coin,.mint dst amount⟩
  | .burn a i q => do
    let coin ← a.get ρ args
    let src ← i.get ρ actor args
    let amount ← q.get args
    return ⟨coin,.burn src amount⟩

/-- Interpret each reference against the original strings, before
    converting quantities or replacing identifiers with ledger indices. -/
structure Input where
  signature : AssetABI.Signature
  fields : AssetPayload.Fields

def Input.has (src : Input) (key : String) (kind : AssetABI.Kind) (value : String) :=
  (⟨key,kind⟩ : AssetABI.Param) ∈ src.signature.params ∧ src.fields.lookup key = some value

def Account.means (ρ : Resolution n) (actor : String) (src : Input) (i : Fin n) :
    Account n → Prop
  | .fixed j => j = i
  | .authority => ρ.account actor = some i
  | .param k => ∃ s, src.has k .account s ∧ ρ.account s = some i

def Asset.means (ρ : Resolution n) (src : Input) (a : Ledger.Asset) : Asset → Prop
  | .fixed b => b = a
  | .param k => ∃ s, src.has k .asset s ∧ ρ.asset s = some a

def Amount.means (src : Input) (q : Nat) : Amount → Prop
  | .quoted z => z = q
  | .param k => src.has k .quantity (AssetNumber.magnitude q) ∧
      AssetNumber.quantity (AssetNumber.magnitude q) = some q ∧
      ∃ d, LedgerScale.AtScale d q

def Describes (ρ : Resolution n) (actor : String) (src : Input) :
    Instruction n → Ledger.Op n → Prop
  | .register a, ⟨b,.registerOnce⟩ => a.means ρ src b
  | .transfer a fromAccount toAccount qty, ⟨b,.transfer i j q⟩ =>
      a.means ρ src b ∧ fromAccount.means ρ actor src i ∧
        toAccount.means ρ actor src j ∧ qty.means src q
  | .mint a toAccount qty, ⟨b,.mint j q⟩ =>
      a.means ρ src b ∧ toAccount.means ρ actor src j ∧ qty.means src q
  | .burn a fromAccount qty, ⟨b,.burn i q⟩ =>
      a.means ρ src b ∧ fromAccount.means ρ actor src i ∧ qty.means src q
  | _,_ => False

variable {src : Input} {op : Ledger.Op n} {line : Instruction n}

def Decoded (src : Input) (args : Values) :=
  AssetValues.decode src.fields src.signature.params = some args

theorem Account.correct {a : Account n} {i : Fin n}
    (read : Decoded src args) (h : a.get ρ actor args = some i) : a.means ρ actor src i := by
  cases a with
  | fixed => exact Option.some.inj h
  | authority => exact h
  | param k =>
    rw [get] at h
    split at h
    · rename_i s seen
      obtain ⟨mem,text,_⟩ := AssetValues.field read seen
      exact ⟨s,⟨mem,text⟩,h⟩
    · contradiction

theorem Asset.correct {a : Asset} {b : Ledger.Asset}
    (read : Decoded src args) (h : a.get ρ args = some b) : a.means ρ src b := by
  cases a with
  | fixed => exact Option.some.inj h
  | param k =>
    rw [get] at h
    split at h
    · rename_i s seen
      obtain ⟨mem,text,_⟩ := AssetValues.field read seen
      exact ⟨s,⟨mem,text⟩,h⟩
    · contradiction

theorem Amount.correct {a : Amount} {q : Nat}
    (read : Decoded src args) (h : a.get args = some q) : a.means src q := by
  cases a with
  | quoted => exact Option.some.inj h
  | param k =>
    rw [get] at h
    split at h
    · rename_i x seen
      cases h
      obtain ⟨mem,text,scale⟩ := AssetValues.quantity read seen
      have ok := (AssetValues.field read seen).2.2
      obtain ⟨_,parsed,eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      exact ⟨⟨mem,text⟩,parsed,scale⟩
    · contradiction

theorem correct (read : Decoded src args) (ok : issue ρ actor args line = some op) :
    Describes ρ actor src line op := by
  cases line <;> simp only [issue,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,
    Option.some.injEq] at ok
  · obtain ⟨_,a,rfl⟩ := ok
    exact Asset.correct read a
  · obtain ⟨_,a,_,i,_,j,_,q,rfl⟩ := ok
    exact ⟨Asset.correct read a,Account.correct read i,Account.correct read j,
      Amount.correct read q⟩
  · obtain ⟨_,a,_,j,_,q,rfl⟩ := ok
    exact ⟨Asset.correct read a,Account.correct read j,Amount.correct read q⟩
  · obtain ⟨_,a,_,i,_,q,rfl⟩ := ok
    exact ⟨Asset.correct read a,Account.correct read i,Amount.correct read q⟩

end SoraSwap.AssetInstruction
