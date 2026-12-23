/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Grants
import SoraSwap.CodeC10Selectors

/-!
Validate the identity and named permission of a deployed contract call.
The local catalog contains instance-scoped named permissions. The artifact
resolver must recognize only the corresponding signed manifest in the
contract's dataspace. Hash and alias record identifiers denote exact values.
-/
namespace SoraSwap.NativeC10Identity
open Iroha (AccountId)
open NativeC10Grants (Grants Granted Request)
open CodeC10Selectors (Kind Authorization Row)

structure Alias where
  name : String
  record : Nat
  deriving DecidableEq

structure Snapshot where
  address : String
  name : Option String
  reverse : Option Alias
  revision : Nat
  code : Nat
  caller : AccountId
  entry : String
  auth : Authorization
  deriving DecidableEq

structure Binding where
  subject : AccountId
  revision : Nat
  active : Option Nat
  retained : Option Nat
  deriving DecidableEq

/-- A successful binding read includes validation against the address.
The artifact read includes committed scope, dataspace, and signature
checks. An unavailable or out-of-scope read cannot support acceptance. -/
structure World where
  binding : String → Option Binding
  current : String → Option Nat
  manifest : String → Nat → Option String
  reverse : String → Option Alias
  aliases : List (String × String)
  present : AccountId → Bool
  grants : Grants

abbrev Catalog := List Row

def aliasValid (w : World) (x : Snapshot) :=
  decide (w.reverse x.address = x.reverse ∧ x.reverse.map Alias.name = x.name) &&
    x.name.all (fun a => decide ((a,x.address) ∈ w.aliases)) &&
    w.aliases.all fun p =>
      decide ((p.2 = x.address → some p.1 = x.name) ∧ (some p.1 = x.name → p.2 = x.address))

def Aliases (w : World) (x : Snapshot) : Prop :=
  w.reverse x.address = x.reverse ∧ x.reverse.map Alias.name = x.name ∧
    ∀ a, (a,x.address) ∈ w.aliases ↔ x.name = some a

def access (w : World) (x : Snapshot) : Bool :=
  match x.auth with
  | .anyone => true
  | .permission name => decide (NativeC10Grants.lookup w.grants x.caller
      (.instanceGrant x.address name) = some true)
  | .runtimeLifecycle => decide (NativeC10Grants.lookup w.grants x.caller
      (.lifecycle x.address x.entry) = some true)

def Permitted (w : World) (x : Snapshot) : Prop :=
  match x.auth with
  | .anyone => True
  | .permission name => Granted w.grants x.caller (.instanceGrant x.address name)
  | .runtimeLifecycle => Granted w.grants x.caller (.lifecycle x.address x.entry)

def callable (nested : Bool) (row : Row) : Bool :=
  match row.kind with
  | .view => nested && decide (row.authorization ≠ .runtimeLifecycle)
  | .kotoage => decide (row.authorization ≠ .runtimeLifecycle)
  | .hajimari | .kaizen => !nested && decide (row.authorization = .runtimeLifecycle)

def inspect (catalog : Catalog) (w : World) (nested : Bool) (x : Snapshot) :
    Option AccountId := do
  let b ← w.binding x.address
  guard (b.revision = x.revision ∧ w.current x.address = some x.code ∧
    b.active = some x.code ∧ b.retained = some x.code ∧ w.present b.subject = true)
  guard (aliasValid w x)
  let contract ← w.manifest x.address x.code
  let row ← CodeC10Selectors.lookup catalog contract x.entry
  guard (row.authorization = x.auth ∧ callable nested row = true ∧ access w x = true)
  return b.subject

structure Live (catalog : Catalog) (w : World) (nested : Bool) (x : Snapshot)
    (subject : AccountId) : Prop where
  binding : w.binding x.address = some ⟨subject,x.revision,some x.code,some x.code⟩
  current : w.current x.address = some x.code
  present : w.present subject = true
  aliases : Aliases w x
  unique : ∀ a, x.name = some a → ∀ addr, (a,addr) ∈ w.aliases → addr = x.address
  selector : ∃ contract row, w.manifest x.address x.code = some contract ∧
    CodeC10Selectors.lookup catalog contract x.entry = some row ∧
    row.authorization = x.auth ∧ callable nested row = true
  permitted : Permitted w x

variable {w : World} {x : Snapshot} {subject : AccountId} {catalog : Catalog} {nested : Bool}

theorem permissions : access w x = true ↔ Permitted w x := by
  unfold access Permitted
  cases x.auth <;> simp [NativeC10Grants.exactGrant]

theorem aliases :
    aliasValid w x = true ↔ Aliases w x ∧
      ∀ a, x.name = some a → ∀ addr, (a,addr) ∈ w.aliases → addr = x.address := by
  simp only [aliasValid,Bool.and_eq_true,decide_eq_true_eq,Option.all_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨rev,name⟩,existsAlias⟩,all⟩
    refine ⟨⟨rev,name,fun a => ⟨fun mem => ((all _ mem).1 rfl).symm,?_⟩⟩,?_⟩
    · intro hit
      exact existsAlias a hit
    · exact fun a hit addr mem => (all _ mem).2 hit.symm
  · rintro ⟨⟨rev,name,iff⟩,only⟩
    refine ⟨⟨⟨rev,name⟩,fun a hit => (iff a).mpr hit⟩,?_⟩
    rintro ⟨a,addr⟩ mem
    exact ⟨fun eq => ((iff a).mp (eq ▸ mem)).symm,fun hit => only a hit.symm addr mem⟩

theorem accepted : inspect catalog w nested x = some subject ↔ Live catalog w nested x subject := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,guard,Option.pure_def]
  constructor
  · rintro ⟨⟨a,v,active,kept⟩,read,rest⟩
    split at rest
    case isFalse => simp at rest
    rename_i ok
    obtain ⟨rfl,current,rfl,rfl,present⟩ := ok
    split at rest
    case isFalse => simp at rest
    rename_i aliasOK
    obtain ⟨_,_,_,_,contract,seen,row,found,last⟩ := rest
    split at last
    case isFalse => simp at last
    rename_i authorized
    simp at last
    subst subject
    exact ⟨read,current,present,(aliases.mp aliasOK).1,(aliases.mp aliasOK).2,
      ⟨contract,row,seen,found,authorized.1,authorized.2.1⟩,permissions.mp authorized.2.2⟩
  · rintro ⟨binding,current,present,rev,only,⟨contract,row,read,found,same,kind⟩,accessOK⟩
    have a := aliases.mpr ⟨rev,only⟩
    have b := permissions.mpr accessOK
    simp [binding,current,present,a,read,found,same,kind,b]

theorem Live.declared (h : Live catalog w nested x subject) :
    ∃ contract row, w.manifest x.address x.code = some contract ∧ row ∈ catalog ∧
      row.contract = contract ∧ row.selector = x.entry ∧ row.authorization = x.auth ∧
      (if nested then CodeC10Selectors.resolve catalog contract x.entry true
        else CodeC10Selectors.deployed catalog contract x.entry) = some x.auth := by
  obtain ⟨c,row,seen,found,same,kind⟩ := h.selector
  have mem := List.mem_of_find?_eq_some found
  have hit := List.find?_some found
  simp only [Bool.and_eq_true,beq_iff_eq] at hit
  refine ⟨c,row,seen,mem,hit.1,hit.2,same,?_⟩
  cases nested <;> cases k : row.kind <;>
    simp [CodeC10Selectors.resolve,CodeC10Selectors.deployed,found,CodeC10Selectors.ordinary,
      k,same,callable] at kind ⊢
  all_goals exact kind.symm

theorem Live.named (h : Live catalog w nested x subject) {name : String}
    (named : x.auth = .permission name) :
    Granted w.grants x.caller (.instanceGrant x.address name) := by
  have a := h.permitted
  unfold Permitted at a
  rw [named] at a
  exact a

theorem Live.stable {v : World} {other : AccountId} (h : Live catalog w nested x subject)
    (later : Live catalog v nested x other) :
    w.current x.address = v.current x.address ∧ w.reverse x.address = v.reverse x.address ∧
    ∀ a, (a,x.address) ∈ w.aliases ↔ (a,x.address) ∈ v.aliases := by
  exact ⟨h.current.trans later.current.symm,h.aliases.1.trans later.aliases.1.symm,
    fun a => (h.aliases.2.2 a).trans (later.aliases.2.2 a).symm⟩

end SoraSwap.NativeC10Identity
