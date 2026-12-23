/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Identity

/-!
Lifecycle checks for a decoded contract record. Identifier values are
the exact unsigned values of their 32-byte fields. Keep dispatch (the
pending marker) separate from height-aware live revalidation.
-/
namespace SoraSwap.NativeC10Lifecycle
open Iroha (AccountId)
open CodeC10Selectors (Kind)
open NativeC10Identity (Binding)

inductive Owner where
  | parliament
  | account (id : AccountId)
  deriving DecidableEq

inductive Origin where
  | direct (deployer : AccountId)
  | parliament (proposer : AccountId) (proposal attempt : Nat)
  deriving DecidableEq

structure Hold where
  incident : Nat
  proposal : Nat
  attempt : Nat
  reason : String
  imposed : UInt64
  expires : UInt64
  deriving DecidableEq

structure Control where
  version : UInt16
  origin : Origin
  owner : Owner
  pendingOwner : Option Owner
  delegated : Bool
  active : Option Nat
  retained : Option Nat
  revision : UInt64
  hold : Option Hold
  deriving DecidableEq

def blank (c : Char) :=
  let n := c.toNat
  decide ((9 ≤ n ∧ n ≤ 13) ∨ (0x2000 ≤ n ∧ n ≤ 0x200a) ∨
    n ∈ [32,0x85,0xa0,0x1680,0x2028,0x2029,0x202f,0x205f,0x3000])

def permittedHold (h : Hold) :=
  decide (h.incident ≠ 0 ∧ h.proposal ≠ 0 ∧ h.attempt ≠ 0 ∧
    0 < h.imposed.toNat ∧ h.imposed.toNat < h.expires.toNat ∧
    h.expires.toNat - h.imposed.toNat ≤ 3600) && h.reason.toList.any (fun c => !blank c)

def permittedOrigin : Origin → Bool
  | .direct _ => true
  | .parliament _ p a => p != 0 && a != 0

def valid (c : Control) :=
  c.version == 1 && c.revision != 0 &&
    (!c.active.isSome || c.active == c.retained) && c.pendingOwner != some c.owner &&
    (c.owner != .parliament || !c.delegated) && permittedOrigin c.origin &&
    c.hold.all permittedHold

def held (height : UInt64) (c : Control) :=
  c.hold.any fun h => decide (h.imposed ≤ height ∧ height < h.expires)

structure Valid (c : Control) : Prop where
  schema : c.version = 1
  revision : c.revision ≠ 0
  active : ∀ k, c.active = some k → c.retained = some k
  owner : c.pendingOwner ≠ some c.owner
  delegation : c.owner = .parliament → c.delegated = false
  origin : ∀ who p a, c.origin = .parliament who p a → p ≠ 0 ∧ a ≠ 0
  emergency : ∀ h, c.hold = some h →
    (h.incident ≠ 0 ∧ h.proposal ≠ 0 ∧ h.attempt ≠ 0 ∧
     0 < h.imposed.toNat ∧ h.imposed.toNat < h.expires.toNat ∧
     h.expires.toNat - h.imposed.toNat ≤ 3600) ∧ ∃ ch ∈ h.reason.toList, blank ch = false

variable {c : Control} {height : UInt64} {code : Nat} {kind : Kind}

theorem validation : valid c = true ↔ Valid c := by
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,bne_iff_ne,
    Option.all_eq_true,permittedHold,List.any_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨v,r⟩,a⟩,o⟩,d⟩,origin⟩,e⟩
    refine ⟨v,r,?_,o,fun h => d.resolve_left (fun no => no h),?_,?_⟩
    · intro k hit
      rcases a with miss|eq
      · simp [hit] at miss
      · exact eq.symm.trans hit
    · intro who p a eq
      simpa [permittedOrigin,eq] using origin
    · intro h hit
      simpa using e h hit
  · intro h
    refine ⟨⟨⟨⟨⟨⟨h.schema,h.revision⟩,?_⟩,h.owner⟩,?_⟩,?_⟩,?_⟩
    · cases eq : c.active with
      | none => exact .inl rfl
      | some k => exact .inr (h.active k eq).symm
    · by_cases eq : c.owner = .parliament
      · exact .inr (h.delegation eq)
      · exact .inl eq
    · cases eq : c.origin with
      | direct => rfl
      | parliament who p a => simpa [permittedOrigin] using h.origin who p a eq
    · exact fun x eq => by simpa using h.emergency x eq

theorem outside : held height c = false ↔
    ∀ h, c.hold = some h → height < h.imposed ∨ h.expires ≤ height := by
  cases hit : c.hold with
  | none => simp [held,hit]
  | some h =>
    simp only [held,hit,Option.any_some,decide_eq_false_iff_not]
    simp
    by_cases lower : h.imposed ≤ height
    · simp [lower,UInt64.not_lt.mpr lower]
    · simp [lower,UInt64.not_le.mp lower]

/-- A failed marker decode is distinct from a missing state key. -/
inductive Marker where
  | absent
  | invalid
  | hajimari (transition code : Nat)
  | kaizen (transition previous code : Nat)
  deriving DecidableEq

def permits : Marker → Nat → Kind → Bool
  | .absent,_,.kotoage | .absent,_,.view => true
  | .hajimari _ h,k,.hajimari | .kaizen _ _ h,k,.kaizen => h == k
  | _,_,_ => false

variable {marker : Marker}

theorem dispatch : permits marker code kind = true ↔
    (marker = .absent ∧ (kind = .kotoage ∨ kind = .view)) ∨
    (kind = .hajimari ∧ ∃ t, marker = .hajimari t code) ∨
    (kind = .kaizen ∧ ∃ t old, marker = .kaizen t old code) := by
  cases marker <;> cases kind <;> simp [permits]

theorem nested (ok : permits marker code kind = true)
    (ordinary : kind = .kotoage ∨ kind = .view) : marker = .absent := by
  rcases dispatch.mp ok with h|h|h
  · exact h.1
  · simp [h.1] at ordinary
  · simp [h.1] at ordinary

/-- A completion check against a later observation includes the exact
transition, not just the new code identity. Storage validation is separate. -/
def unchanged (expected current : Marker) (code : Nat) (active : Option Nat) :=
  current == expected && active == some code

theorem completion {later : Marker} {active : Option Nat}
    (eligible : permits marker code kind = true)
    (ok : unchanged marker later code active = true) :
    later = marker ∧ active = some code ∧ permits later code kind = true := by
  simp only [unchanged,Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨ok.1,ok.2,by rw [ok.1]; exact eligible⟩

structure Record where
  subject : AccountId
  control : Control
  deriving DecidableEq

def binding (r : Record) : Binding :=
  ⟨r.subject,r.control.revision.toNat,r.control.active,r.control.retained⟩

def check (height : UInt64) (id : AccountId) (present : AccountId → Bool)
    (active : Option Nat) (r : Record) :=
  r.subject == id && valid r.control && present r.subject && r.control.active == active &&
    !held height r.control

structure Active (height : UInt64) (id : AccountId) (present : AccountId → Bool)
    (indexed : Option Nat) (r : Record) : Prop where
  identity : r.subject = id
  control : Valid r.control
  existsAccount : present r.subject = true
  indexedAt : r.control.active = indexed
  safe : ∀ h, r.control.hold = some h → height < h.imposed ∨ h.expires ≤ height

theorem checked {id : AccountId} {present : AccountId → Bool} {active : Option Nat} {r : Record} :
    check height id present active r = true ↔ Active height id present active r := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,validation,Bool.not_eq_true',outside]
  exact ⟨fun ⟨⟨⟨⟨a,b⟩,d⟩,e⟩,f⟩ => ⟨a,b,d,e,f⟩,fun h =>
    ⟨⟨⟨⟨h.identity,h.control⟩,h.existsAccount⟩,h.indexedAt⟩,h.safe⟩⟩

end SoraSwap.NativeC10Lifecycle
