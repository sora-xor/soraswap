/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetFrame
import SoraSwap.AssetMaps

/-!
Recover the contract frame, choose a generated selector, and read a typed
account or asset. A missing observation is distinct from an absent entry.
-/
namespace SoraSwap.MapRead
open AssetBinding (Binding)
open AssetFrame (Frame)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open AssetMaps (Rule Key Fallback)
open AssetValues (Value)
open AssetABI (Kind)

abbrev Principal (n : Nat) := Sum (Fin n) Ledger.Asset

variable {n : Nat} {ρ : Resolution n} {t : Ticket} {b : Binding} {slot : String}
  {i : Nat} {f : Frame} {r : Rule} {address : String} {key v : Value} {p : Principal n}

def select (b : Binding) (slot : String) : Option (Frame × Rule) := do
  let f ← AssetFrame.locate b slot
  let r ← AssetMaps.all.find? fun r =>
    decide (r.root = b.root ∧ r.writer = f.name ∧ r.expression = f.expr)
  return (f,r)

def recognized (b : Binding) (slot : String) := (select b slot).isSome

def argument (t : Ticket) (field : String) : Option Value :=
  (AssetValues.decode t.args t.signature.params).bind fun vs => vs.lookup field

/-- Only an observed absence permits the default key. Indirect selectors
    have both key and result of type Name. -/
def lookupKey (ρ : Resolution n) (t : Ticket) (address : String) (i : Nat) :
    Key → Option Value
  | .signed field => argument t field
  | .observed label => ρ.storage.observed t address label i
  | .indirect field state fallback => do
    let input ← argument t field
    if input.kind ≠ .name then none else
      let entry ← ρ.storage.mapAt address state input
      let k := entry.getD ((fallback.map Value.name).getD input)
      if k.kind = .name then some k else none

def resolve (ρ : Resolution n) : Kind → Value → Option (Principal n)
  | .account, .account s => (ρ.account s).map Sum.inl
  | .asset, .asset s => (ρ.asset s).map Sum.inr
  | _, _ => none

def onAbsent (ρ : Resolution n) (t : Ticket) (address : String) (key : Value) :
    Kind → Fallback → Option (Principal n)
  | .account, .authority => ((t.fields "authority").bind ρ.account).map Sum.inl
  | .account, .scalar field => (ρ.storage.accountAt address field).map Sum.inl
  | .asset, .scalar field => (ρ.storage.assetAt address field).map Sum.inr
  | .asset, .alternate state literal => do
    let alt ← ρ.storage.mapAt address state key
    resolve ρ .asset (alt.getD (.asset literal))
  | _, _ => none

def load (ρ : Resolution n) (t : Ticket) (address : String) (key : Value) (r : Rule) :
    Option (Principal n) :=
  match ρ.storage.mapAt address r.state key with
  | some (some found) => resolve ρ r.result found
  | some none => onAbsent ρ t address key r.result r.fallback
  | none => none

/-- The reviewed map selectors only run in the original contract context. -/
def evaluate (ρ : Resolution n) (t : Ticket) (f : Frame) (r : Rule) (i : Nat) :
    Option (Principal n) :=
  if r.root = t.signature.root ∧ f.owner = t.contract ∧
      AssetFrame.context ρ t f = some ⟨t.address,none⟩ then do
    let key ← lookupKey ρ t t.address i r.key
    if key.kind = r.keyKind then load ρ t t.address key r else none
  else none

/-- An outer none means this slot isn't a map read. A recognized read
    with no admissible result yields some none and must fail alignment. -/
def value (ρ : Resolution n) (t : Ticket) (b : Binding) (slot : String) (i : Nat) :
    Option (Option (Sum (Fin n) Ledger.Asset)) :=
  (select b slot).map fun pair => evaluate ρ t pair.1 pair.2 i

theorem value_recognized (ρ : Resolution n) (t : Ticket) (b : Binding) (slot : String) (i : Nat) :
    (value ρ t b slot i).isSome = recognized b slot := by
  simp [value,recognized]


/-- A key read from the ticket is a declared parameter with its original,
    canonically parsed spelling. Ticket validity binds that spelling to the request. -/
def Declared (t : Ticket) (field : String) (v : Value) : Prop :=
  (⟨field,v.kind⟩ : AssetABI.Param) ∈ t.signature.params ∧
    t.args.lookup field = some v.text ∧ AssetValues.parse v.text v.kind = some v

theorem argument_declared {field : String} (ok : argument t field = some v) :
    Declared t field v := by
  obtain ⟨_,decoded,seen⟩ := Option.bind_eq_some_iff.mp ok
  exact AssetValues.field decoded seen

def KeySource (ρ : Resolution n) (t : Ticket) (address : String) (i : Nat) (k : Value) :
    Key → Prop
  | .signed field => Declared t field k
  | .observed label => ρ.storage.observed t address label i = some k
  | .indirect field state fallback =>
    ∃ input, Declared t field input ∧ input.kind = .name ∧ k.kind = .name ∧
      (ρ.storage.mapAt address state input = some (some k) ∨
       (ρ.storage.mapAt address state input = some none ∧
        k = (fallback.map Value.name).getD input))

theorem key_source {selector : Key}
    (ok : lookupKey ρ t address i selector = some key) :
    KeySource ρ t address i key selector := by
  cases selector with
  | signed => exact argument_declared ok
  | observed => exact ok
  | indirect field state fallback =>
    rw [lookupKey] at ok
    obtain ⟨input,arg,read⟩ := Option.bind_eq_some_iff.mp ok
    split at read
    · contradiction
    · obtain ⟨entry,got,result⟩ := Option.bind_eq_some_iff.mp read
      dsimp only at result
      split at result
      · cases result
        refine ⟨input,argument_declared arg,Decidable.not_not.mp ‹_›,‹_›,?_⟩
        cases entry with
        | none => exact Or.inr ⟨got,rfl⟩
        | some => exact Or.inl got
      · contradiction

/-- A present entry must have the required type and resolve to the exact
    ledger identifier. A value of another type cannot invoke a default. -/
def Resolved (ρ : Resolution n) (kind : Kind) (v : Value) (p : Principal n) : Prop :=
  (∃ s j, kind = .account ∧ v = .account s ∧ ρ.account s = some j ∧ p = .inl j) ∨
  (∃ s a, kind = .asset ∧ v = .asset s ∧ ρ.asset s = some a ∧ p = .inr a)

theorem resolve_iff {kind : Kind} : resolve ρ kind v = some p ↔ Resolved ρ kind v p := by
  cases kind <;> cases v <;> simp [resolve,Resolved,Option.map_eq_some_iff,eq_comm (a := p)]

def Defaulted (ρ : Resolution n) (t : Ticket) (address : String) (key : Value) (p : Principal n) :
    Kind → Fallback → Prop
  | .account, .authority =>
    ∃ s j, t.fields "authority" = some s ∧ ρ.account s = some j ∧ p = .inl j
  | .account, .scalar field => ∃ j, ρ.storage.accountAt address field = some j ∧ p = .inl j
  | .asset, .scalar field => ∃ a, ρ.storage.assetAt address field = some a ∧ p = .inr a
  | .asset, .alternate field literal =>
    ∃ entry, ρ.storage.mapAt address field key = some entry ∧
      Resolved ρ .asset (entry.getD (.asset literal)) p
  | _, _ => False

theorem default_iff {kind : Kind} {fallback : Fallback} :
    onAbsent ρ t address key kind fallback = some p ↔
      Defaulted ρ t address key p kind fallback := by
  cases kind <;> cases fallback <;>
    simp [onAbsent,Defaulted,Option.map_eq_some_iff,Option.bind_eq_some_iff,
      resolve_iff,eq_comm (a := p)]

def Read (ρ : Resolution n) (t : Ticket) (address : String) (key : Value) (r : Rule)
    (p : Principal n) : Prop :=
  (∃ v, ρ.storage.mapAt address r.state key = some (some v) ∧ Resolved ρ r.result v p) ∨
  (ρ.storage.mapAt address r.state key = some none ∧
    Defaulted ρ t address key p r.result r.fallback)

theorem load_iff : load ρ t address key r = some p ↔ Read ρ t address key r p := by
  cases obs : ρ.storage.mapAt address r.state key with
  | none => simp [load,Read,obs]
  | some entry => cases entry <;> simp [load,Read,obs,default_iff,resolve_iff]

theorem selected (ok : select b slot = some (f,r)) :
    AssetFrame.locate b slot = some f ∧ r ∈ AssetMaps.all ∧
    r.root = b.root ∧ r.writer = f.name ∧ r.expression = f.expr := by
  obtain ⟨_,loc,found⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,hit,eq⟩ := Option.bind_eq_some_iff.mp found
  cases eq
  have matchesRule := List.find?_some hit
  exact ⟨loc,List.mem_of_find?_eq_some hit,of_decide_eq_true matchesRule⟩

theorem value_evidence (ok : value ρ t b slot i = some (some p)) :
    ∃ f r key, AssetFrame.locate b slot = some f ∧ r ∈ AssetMaps.all ∧
      r.root = b.root ∧ r.writer = f.name ∧ r.expression = f.expr ∧
      r.root = t.signature.root ∧ f.owner = t.contract ∧
      AssetFrame.Route ρ.storage ⟨t.address,none⟩ t.contract f.before ⟨t.address,none⟩ ∧
      KeySource ρ t t.address i key r.key ∧ key.kind = r.keyKind ∧
      Read ρ t t.address key r p := by
  obtain ⟨⟨f,r⟩,sel,yes⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨loc,mem,root,writer,expr⟩ := selected sel
  change evaluate ρ t f r i = some p at yes
  rw [evaluate] at yes
  split at yes
  · rename_i checked
    obtain ⟨key,src,result⟩ := Option.bind_eq_some_iff.mp yes
    split at result
    · exact ⟨f,r,key,loc,mem,root,writer,expr,checked.1,checked.2.1,
        AssetFrame.follow_iff.mp checked.2.2,key_source src,‹_›,load_iff.mp result⟩
    · contradiction
  · contradiction

end SoraSwap.MapRead
