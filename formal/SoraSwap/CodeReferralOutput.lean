/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeReferralFunds

/-!
Changing the credential store, protected strings, signer population
and private records may affect whether a stream is released. For the
same public renderer and scoped inputs it cannot choose a different
successful stream. Retain both sets of exclusions on the shared bytes.
-/
namespace SoraSwap.CodeReferralOutput
open CodeReferralAdaptive (Response Policy Plan collect release)
open CodeReferralSession (Scope Same)
open CodeReferralFunds (Balances uses Compatible)
open CodeReferralRelease (Chunks)
open CodePolicy (Loaded)
open CodeRoutePublication (Safe)
open ReferralExecution (Config Registry)
open SignerTimeline (Population Event)
open SigningFiles (Bytes)

variable {n m : Nat} {b : Scope m}

structure Inputs (n m : Nat) where
  state : Registry n m
  grant : Policy n m
  population : Population
  events : List (Event population)
  idle : List Nat
  texts : List String
  codecs : ResponseTokens.Codecs
  credentials : ClientEcho.Credentials

structure Format (n m : Nat) where
  render : List (Response n m) → Chunks
  prior : Chunks
  later : Chunks

def raw (file : CodeImage.File) (digits : Option Nat) (cfg : Config n) (plan : Plan n b)
    (fmt : Format n m) (u : Inputs n m) :=
  fmt.prior ++ fmt.render (collect file digits cfg u.grant u.state plan) ++ fmt.later

def publish (file : CodeImage.File) (digits : Option Nat) (cfg : Config n) (plan : Plan n b)
    (fmt : Format n m) (u : Inputs n m) :=
  release file digits cfg u.grant u.state plan fmt.render fmt.prior fmt.later
    u.codecs u.credentials u.events u.idle u.texts

def Protected (u : Inputs n m) (out : Chunks) :=
  PrivateCoverage.Complete u.codecs u.credentials u.events u.idle u.texts ∧
    ∀ i, CredentialBinding.Uses u.events i ∨ i ∈ u.idle →
      Safe u.population i u.codecs u.texts (out.map Prod.snd).flatten

variable {digits : Option Nat} {x : Loaded} {cfg : Config n} {plan : Plan n b} {fmt : Format n m}
  {u v : Inputs n m} {payer : Fin n → Prop}

structure Related (cfg : Config n) (plan : Plan n b) (payer : Fin n → Prop)
    (u v : Inputs n m) : Prop where
  shared : Same b u.state.book v.state.book
  custody : payer cfg.treasury
  funds : Balances cfg.asset payer u.state.ledger v.state.ledger
  policies : Compatible cfg payer b u.grant v.grant
  allowed : uses payer plan

theorem same (ok : CodeReferralImage.Checked x) (related : Related cfg plan payer u v) :
    raw x.file digits cfg plan fmt u = raw x.file digits cfg plan fmt v := by
  rw [raw,raw,CodeReferralFunds.equal ok related.shared related.custody
    related.funds related.policies plan related.allowed]

theorem emitted {file : CodeImage.File} {out : Chunks}
    (issued : publish file digits cfg plan fmt u = some out) :
    out = raw file digits cfg plan fmt u ∧ Protected u out :=
  CodeReferralAdaptive.safe issued

theorem joint {a d : Chunks}
    (ok : CodeReferralImage.Checked x) (related : Related cfg plan payer u v)
    (one : publish x.file digits cfg plan fmt u = some a)
    (two : publish x.file digits cfg plan fmt v = some d) :
    a = d ∧ Protected u a ∧ Protected v a := by
  obtain ⟨left,first⟩ := emitted one
  obtain ⟨right,second⟩ := emitted two
  have eq := left.trans ((same (digits := digits) ok related).trans right.symm)
  exact ⟨eq,first,eq.symm ▸ second⟩

theorem observation (ok : CodeReferralImage.Checked x) (related : Related cfg plan payer u v) :
    publish x.file digits cfg plan fmt u = publish x.file digits cfg plan fmt v ↔
      (publish x.file digits cfg plan fmt u).isSome = (publish x.file digits cfg plan fmt v).isSome := by
  refine ⟨congrArg Option.isSome,?_⟩
  cases left : publish x.file digits cfg plan fmt u <;> cases right : publish x.file digits cfg plan fmt v
  · intro; rfl
  · intro; contradiction
  · intro; contradiction
  · intro; exact congrArg some (joint ok related left right).1

theorem rejection {file : CodeImage.File} {i : Nat}
    (listed : CredentialBinding.Uses u.events i ∨ i ∈ u.idle)
    (bad : ¬ Safe u.population i u.codecs u.texts (raw file digits cfg plan fmt u |>.map Prod.snd).flatten) :
    publish file digits cfg plan fmt u = none := by
  cases result : publish file digits cfg plan fmt u with
  | none => rfl
  | some out =>
    obtain ⟨eq,_,safe⟩ := emitted result
    exact (bad (eq ▸ safe i listed)).elim

end SoraSwap.CodeReferralOutput
