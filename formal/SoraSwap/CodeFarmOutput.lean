/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmAdaptive
import SoraSwap.CodeFarmOrigins

/-! Guard the entire rendered byte stream, including adjacent chunks
and file boundaries. A refusal is observable. Two successful releases
share the same bytes and meet both populations' exclusion checks. -/
namespace SoraSwap.CodeFarmOutput
open CodeFarmAdaptive (Response Policy Plan collect Compatible independent)
open CodeFarmClaim (Host Accurate)
open CodeFarmScope (Scope)
open CodeFarmFunds (Same)
open CodeFarmOrigins (Chunks)
open CodePolicy (Loaded)
open CodeRoutePublication (Safe)
open FarmCustody (Venue)
open FarmCalls (Snapshot)
open SignerTimeline (Population Event)

variable {n : Nat} {b : Scope n}

structure Inputs (n : Nat) where
  host : Host
  state : Snapshot n
  grant : Policy n
  population : Population
  events : List (Event population)
  idle : List Nat
  texts : List String
  codecs : ResponseTokens.Codecs
  credentials : ClientEcho.Credentials

structure Format (n : Nat) where
  render : List (Response n) → Chunks
  prior : Chunks
  later : Chunks

def raw (file : CodeImage.File) (v : Venue n) (plan : Plan n b) (fmt : Format n) (u : Inputs n) :=
  fmt.prior ++ fmt.render (collect file u.host v u.grant u.state plan) ++ fmt.later

def publish (file : CodeImage.File) (v : Venue n) (plan : Plan n b) (fmt : Format n)
    (u : Inputs n) : Option Chunks := do
  let all := raw file v plan fmt u
  guard (PrivateCoverage.scan u.codecs u.credentials u.events u.idle u.texts all)
  return all

def Protected (u : Inputs n) (out : Chunks) :=
  PrivateCoverage.Complete u.codecs u.credentials u.events u.idle u.texts ∧
    ∀ i, CredentialBinding.Uses u.events i ∨ i ∈ u.idle →
      Safe u.population i u.codecs u.texts (out.map Prod.snd).flatten

structure Related (b : Scope n) (v : Venue n) (u w : Inputs n) : Prop where
  first : Accurate u.host v
  second : Accurate w.host v
  shared : Same b v u.state w.state
  policies : Compatible b v u.grant w.grant
  custody : b.payer v.treasury

variable {x y : Loaded} {v : Venue n} {plan : Plan n b} {fmt : Format n} {u w : Inputs n}

theorem same (left : CodeFarmImage.Checked x) (right : CodeFarmImage.Checked y)
    (related : Related b v u w) :
    raw x.file v plan fmt u = raw y.file v plan fmt w := by
  rw [raw,raw,independent left right related.first related.second related.shared
    related.policies related.custody plan]

theorem emitted {file : CodeImage.File} {out : Chunks}
    (issued : publish file v plan fmt u = some out) :
    out = raw file v plan fmt u ∧ Protected u out := by
  unfold publish at issued
  simp [guard] at issued
  split at issued
  · rename_i pass
    simp at issued
    subst out
    exact ⟨rfl,(PrivateCoverage.scan_iff.mp pass).1,fun _ used =>
      ⟨PrivateCoverage.signer pass used,PrivateCoverage.signer_text pass used,
        fun _ hit _ live choices => PrivateCoverage.sensitive pass hit live choices⟩⟩
  · contradiction

theorem joint {a d : Chunks}
    (left : CodeFarmImage.Checked x) (right : CodeFarmImage.Checked y) (related : Related b v u w)
    (one : publish x.file v plan fmt u = some a)
    (two : publish y.file v plan fmt w = some d) :
    a = d ∧ Protected u a ∧ Protected w a := by
  obtain ⟨oneRaw,first⟩ := emitted one
  obtain ⟨twoRaw,second⟩ := emitted two
  have eq := oneRaw.trans ((same left right related).trans twoRaw.symm)
  exact ⟨eq,first,eq.symm ▸ second⟩

theorem observation (left : CodeFarmImage.Checked x) (right : CodeFarmImage.Checked y)
    (related : Related b v u w) :
    publish x.file v plan fmt u = publish y.file v plan fmt w ↔
      (publish x.file v plan fmt u).isSome = (publish y.file v plan fmt w).isSome := by
  refine ⟨congrArg Option.isSome,?_⟩
  cases one : publish x.file v plan fmt u <;> cases two : publish y.file v plan fmt w
  · intro; rfl
  · intro; contradiction
  · intro; contradiction
  · intro; exact congrArg some (joint left right related one two).1

theorem rejection {file : CodeImage.File} {i : Nat}
    (listed : CredentialBinding.Uses u.events i ∨ i ∈ u.idle)
    (bad : ¬ Safe u.population i u.codecs u.texts (raw file v plan fmt u |>.map Prod.snd).flatten) :
    publish file v plan fmt u = none := by
  cases result : publish file v plan fmt u with
  | none => rfl
  | some out =>
    obtain ⟨eq,_,safe⟩ := emitted result
    exact (bad (eq ▸ safe i listed)).elim

end SoraSwap.CodeFarmOutput
