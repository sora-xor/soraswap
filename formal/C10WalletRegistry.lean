/- SPDX-License-Identifier: Apache-2.0 -/
import C10UserLegs
import SoraSwap.SignerRoster
import SoraSwap.SeedIntervals

namespace WalletRegistry
open SoraSwap
open SignerTimeline (Population Event)
open NativeOwnerRules (Encoding owner)
open NativeC10Consent (Users)
open NativeC10Stream (Row)
open NativeC10UserSet (profiles agrees)
open CredentialBinding (Uses)
set_option Elab.async false

variable {p q : Population} {es fs : List (Event p)} {idle js ks : List Nat}
  {rows : List Row} {enc : Encoding} {guard base : Users} {i j : Nat} {acct : Iroha.AccountId}

def ids (es : List (Event p)) (idle : List Nat) (rows : List Row) :=
  SignerRoster.ids es (idle ++ rows.flatMap fun row => row.policy.idle)

def InScope (es : List (Event p)) (idle : List Nat) (rows : List Row) (i : Nat) :=
  Uses es i ∨ i ∈ idle ∨ ∃ a ∈ rows, i ∈ a.policy.idle

/-- Extend any existing protection policy using only public verification keys. -/
def users (enc : Encoding) (base : Users) (p : Population) (js : List Nat) : Users :=
  fun acct => base acct || NativeC10UserSet.protect enc (profiles p js) acct

def covers (enc : Encoding) (guard : Users) (p : Population) (js : List Nat) :=
  js.all fun i => guard (owner enc (p.verification i))

def coherent (enc : Encoding) (p : Population) (js : List Nat) :=
  let keys := profiles p js
  keys.all (agrees enc keys)

/-- Run privately. All idle profiles must also bind their verification key. -/
def valid (enc : Encoding) (guard : Users) (p : Population) (js : List Nat) :=
  SignerRoster.bound EdPublic.derive p js && covers enc guard p js && coherent enc p js

theorem member : i ∈ ids es idle rows ↔ InScope es idle rows i := by
  rw [ids,SignerRoster.mem,List.mem_append,List.mem_flatMap,InScope]

theorem accounts : users enc base p js acct = true ↔
    base acct = true ∨ ∃ i ∈ js, owner enc (p.verification i) = acct := by
  simp only [users,Bool.or_eq_true,NativeC10UserSet.protected_iff,profiles,List.mem_map]
  constructor
  · rintro (old | ⟨key,⟨i,mem,rfl⟩,eq⟩)
    · exact .inl old
    · exact .inr ⟨i,mem,eq⟩
  · rintro (old | ⟨i,mem,eq⟩)
    · exact .inl old
    · exact .inr ⟨_,⟨i,mem,rfl⟩,eq⟩

theorem enrolled : users enc base p (ids es idle rows) acct = true ↔
    base acct = true ∨ ∃ i, InScope es idle rows i ∧ owner enc (p.verification i) = acct := by
  simp only [accounts,member]

theorem covers_iff : covers enc guard p js = true ↔
    ∀ i ∈ js, guard (owner enc (p.verification i)) = true := by
  simp only [covers,List.all_eq_true]

theorem automatic : covers enc (users enc base p js) p js = true := by
  exact covers_iff.mpr fun i h => accounts.mpr (.inr ⟨i,h,rfl⟩)

theorem least (preserve : ∀ a, base a = true → guard a = true)
    (all : covers enc guard p js = true) (hit : users enc base p js acct = true) :
    guard acct = true := by
  rcases accounts.mp hit with old | ⟨i,mem,rfl⟩
  · exact preserve _ old
  · exact covers_iff.mp all i mem

theorem independent (members : ∀ id, id ∈ js ↔ id ∈ ks)
    (pub : ∀ id ∈ js, p.verification id = q.verification id) :
    users enc base p js = users enc base q ks := by
  unfold users
  rw [(NativeC10UserSet.independent (enc := enc) members pub).1]

theorem extend (hit : users enc base p (ids es idle rows) acct = true) :
    users enc base p (ids (es ++ fs) idle rows) acct = true := by
  simp only [accounts,ids,SignerRoster.ids,SignerRoster.append,List.mem_append] at hit ⊢
  rcases hit with old | ⟨i,h,eq⟩
  · exact .inl old
  · exact .inr ⟨i,h.imp_left Or.inl,eq⟩

theorem coherent_iff : coherent enc p js = true ↔
    ∀ i ∈ js, ∀ j ∈ js, owner enc (p.verification i) = owner enc (p.verification j) →
      p.verification i = p.verification j := by
  simp only [coherent,List.all_eq_true,NativeC10UserSet.agrees_iff]
  constructor
  · exact fun ok i a j b => ok _ (List.mem_map_of_mem b) _ (List.mem_map_of_mem a)
  · intro ok x h y k
    obtain ⟨j,b,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,a,rfl⟩ := List.mem_map.mp k
    exact ok i a j b

theorem valid_iff : valid enc guard p js = true ↔
    (∀ i ∈ js, p.verification i = EdPublic.derive (p.secret i)) ∧
    (∀ i ∈ js, guard (owner enc (p.verification i)) = true) ∧
    ∀ i ∈ js, ∀ j ∈ js, owner enc (p.verification i) = owner enc (p.verification j) →
      p.verification i = p.verification j := by
  simp only [valid,Bool.and_eq_true,SignerRoster.bound_iff,covers_iff,coherent_iff,and_assoc]

theorem canonical : valid enc (users enc base p js) p js =
    (SignerRoster.bound EdPublic.derive p js && coherent enc p js) := by
  rw [valid,automatic,Bool.and_true]

theorem same (members : ∀ id, id ∈ js ↔ id ∈ ks) :
    valid enc guard p js = valid enc guard p ks := by
  rw [Bool.eq_iff_iff,valid_iff,valid_iff]
  simp only [members]

open Lean in
run_elab do
  for name in #[`WalletRegistry.member,
      `WalletRegistry.accounts,
      `WalletRegistry.enrolled,
      `WalletRegistry.covers_iff,
      `WalletRegistry.automatic,
      `WalletRegistry.least,
      `WalletRegistry.independent,
      `WalletRegistry.extend,
      `WalletRegistry.coherent_iff,
      `WalletRegistry.valid_iff,
      `WalletRegistry.canonical,
      `WalletRegistry.same] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WalletRegistry
