/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentIsolation

/-!
Changing the credential store, protected strings, signer population
and private records may affect whether a stream is released. For the
same public renderer and scoped inputs it cannot choose a different
successful stream. Retain both sets of exclusions on the shared bytes.
-/
namespace SoraSwap.CodeIntentOutput
open CodeIntentAdaptive (Response Policy Plan collect release)
open CodeIntentSession (Scope Same)
open CodeIntentFunds (Balances)
open CodeIntentIsolation (uses Compatible)
open CodeIntentRelease (Chunks)
open CodeIntentSelect (Registry)
open CodePolicy (Loaded)
open CodeRoutePublication (Safe)
open Escrow (Config State)
open SignerTimeline (Population Event)
open SigningFiles (Bytes)

variable {n : Nat} {b : Scope}

structure Inputs (n : Nat) where
  state : State n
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

def raw (file : CodeImage.File) (m : Registry) (cfg : Config n) (plan : Plan n b)
    (fmt : Format n) (u : Inputs n) :=
  fmt.prior ++ fmt.render (collect file m cfg u.grant u.state plan) ++ fmt.later

def publish (file : CodeImage.File) (m : Registry) (cfg : Config n) (plan : Plan n b)
    (fmt : Format n) (u : Inputs n) :=
  release file m cfg u.grant u.state plan fmt.render fmt.prior fmt.later
    u.codecs u.credentials u.events u.idle u.texts

def Protected (u : Inputs n) (out : Chunks) :=
  PrivateCoverage.Complete u.codecs u.credentials u.events u.idle u.texts ∧
    ∀ i, CredentialBinding.Uses u.events i ∨ i ∈ u.idle →
      Safe u.population i u.codecs u.texts (out.map Prod.snd).flatten

variable {m : Registry} {x : Loaded} {cfg : Config n} {plan : Plan n b} {fmt : Format n}
  {u v : Inputs n} {payer : Fin n → Prop} {limit : (Ledger.Asset → Nat) → Prop}

structure Related (cfg : Config n) (plan : Plan n b) (payer : Fin n → Prop)
    (limit : (Ledger.Asset → Nat) → Prop) (u v : Inputs n) : Prop where
  shared : Same b u.state v.state
  custody : payer cfg.custody
  funds : Balances payer u.state.ledger v.state.ledger
  policies : Compatible payer b limit u.grant v.grant
  left : limit u.state.ledger.supply
  right : limit v.state.ledger.supply
  allowed : uses payer plan

theorem same (ok : CodeIntentImage.Checked x) (related : Related cfg plan payer limit u v) :
    raw x.file m cfg plan fmt u = raw x.file m cfg plan fmt v := by
  rw [raw,raw,CodeIntentIsolation.equal ok related.shared related.custody
    related.funds related.policies related.left related.right plan related.allowed]

theorem emitted {file : CodeImage.File} {out : Chunks}
    (issued : publish file m cfg plan fmt u = some out) :
    out = raw file m cfg plan fmt u ∧ Protected u out :=
  CodeIntentAdaptive.safe issued

theorem joint {a d : Chunks}
    (ok : CodeIntentImage.Checked x) (related : Related cfg plan payer limit u v)
    (one : publish x.file m cfg plan fmt u = some a)
    (two : publish x.file m cfg plan fmt v = some d) :
    a = d ∧ Protected u a ∧ Protected v a := by
  obtain ⟨left,first⟩ := emitted one
  obtain ⟨right,second⟩ := emitted two
  have eq := left.trans ((same (m := m) ok related).trans right.symm)
  exact ⟨eq,first,eq.symm ▸ second⟩

theorem observation (ok : CodeIntentImage.Checked x) (related : Related cfg plan payer limit u v) :
    publish x.file m cfg plan fmt u = publish x.file m cfg plan fmt v ↔
      (publish x.file m cfg plan fmt u).isSome = (publish x.file m cfg plan fmt v).isSome := by
  refine ⟨congrArg Option.isSome,?_⟩
  cases left : publish x.file m cfg plan fmt u <;> cases right : publish x.file m cfg plan fmt v
  · intro; rfl
  · intro; contradiction
  · intro; contradiction
  · intro; exact congrArg some (joint ok related left right).1

theorem rejection {file : CodeImage.File} {i : Nat}
    (listed : CredentialBinding.Uses u.events i ∨ i ∈ u.idle)
    (bad : ¬ Safe u.population i u.codecs u.texts (raw file m cfg plan fmt u |>.map Prod.snd).flatten) :
    publish file m cfg plan fmt u = none := by
  cases result : publish file m cfg plan fmt u with
  | none => rfl
  | some out =>
    obtain ⟨eq,_,safe⟩ := emitted result
    exact (bad (eq ▸ safe i listed)).elim

end SoraSwap.CodeIntentOutput
