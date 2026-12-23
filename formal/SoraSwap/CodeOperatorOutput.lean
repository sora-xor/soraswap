/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorFunds

/-!
Changing the credential store, protected strings, signer population
and private records may affect whether a stream is released. For the
same public renderer and scoped inputs it cannot choose a different
successful stream. Retain both sets of exclusions on the shared bytes.
-/
namespace SoraSwap.CodeOperatorOutput
open CodeOperatorAdaptive (Response Policy Plan collect release)
open CodeOperatorSession (Scope Same)
open CodeOperatorFunds (Balances uses Compatible Payers)
open CodeOperatorRelease (Chunks)
open CodePolicy (Loaded)
open CodeRoutePublication (Safe)
open OperatorExecution (State)
open CodeOperatorSelect (Registry)
open SignerTimeline (Population Event)
open SigningFiles (Bytes)

variable {n m : Nat} {b : Scope m}

structure Inputs (n m : Nat) where
  state : State n m
  grant : Policy n m
  population : Population
  events : List (Event population)
  idle : List Nat
  texts : List String
  codecs : ResponseTokens.Codecs
  credentials : ClientEcho.Credentials

structure Format (n m : Nat) where
  render : List (Response n) → Chunks
  prior : Chunks
  later : Chunks

def raw (file : CodeImage.File) (assets : Registry) (h : Fin m → Nat) (plan : Plan n b)
    (fmt : Format n m) (u : Inputs n m) :=
  fmt.prior ++ fmt.render (collect file assets u.grant u.state h plan) ++ fmt.later

def publish (file : CodeImage.File) (assets : Registry) (h : Fin m → Nat) (plan : Plan n b)
    (fmt : Format n m) (u : Inputs n m) :=
  release file assets u.grant u.state h plan fmt.render fmt.prior fmt.later
    u.codecs u.credentials u.events u.idle u.texts

def Protected (u : Inputs n m) (out : Chunks) :=
  PrivateCoverage.Complete u.codecs u.credentials u.events u.idle u.texts ∧
    ∀ i, CredentialBinding.Uses u.events i ∨ i ∈ u.idle →
      Safe u.population i u.codecs u.texts (out.map Prod.snd).flatten

variable {assets : Registry} {x : Loaded} {h : Fin m → Nat} {plan : Plan n b} {fmt : Format n m}
  {u v : Inputs n m} {payer : Payers n}

structure Related (file : CodeImage.File) (assets : Registry) (h : Fin m → Nat) (plan : Plan n b) (payer : Payers n)
    (u v : Inputs n m) : Prop where
  shared : Same b u.state v.state
  funds : Balances payer u.state.ledger v.state.ledger
  policies : Compatible payer b u.grant v.grant
  allowed : uses file assets payer u.grant u.state h plan

theorem same (ok : CodeOperatorImage.Checked x) (related : Related x.file assets h plan payer u v) :
    raw x.file assets h plan fmt u = raw x.file assets h plan fmt v := by
  rw [raw,raw,CodeOperatorFunds.equal ok related.shared
    related.funds related.policies h plan related.allowed]

theorem emitted {file : CodeImage.File} {out : Chunks}
    (issued : publish file assets h plan fmt u = some out) :
    out = raw file assets h plan fmt u ∧ Protected u out :=
  CodeOperatorAdaptive.safe issued

theorem joint {a d : Chunks}
    (ok : CodeOperatorImage.Checked x) (related : Related x.file assets h plan payer u v)
    (one : publish x.file assets h plan fmt u = some a)
    (two : publish x.file assets h plan fmt v = some d) :
    a = d ∧ Protected u a ∧ Protected v a := by
  obtain ⟨left,first⟩ := emitted one
  obtain ⟨right,second⟩ := emitted two
  have eq := left.trans ((same ok related).trans right.symm)
  exact ⟨eq,first,eq.symm ▸ second⟩

theorem observation (ok : CodeOperatorImage.Checked x) (related : Related x.file assets h plan payer u v) :
    publish x.file assets h plan fmt u = publish x.file assets h plan fmt v ↔
      (publish x.file assets h plan fmt u).isSome = (publish x.file assets h plan fmt v).isSome := by
  refine ⟨congrArg Option.isSome,?_⟩
  cases left : publish x.file assets h plan fmt u <;> cases right : publish x.file assets h plan fmt v
  · intro; rfl
  · intro; contradiction
  · intro; contradiction
  · intro; exact congrArg some (joint ok related left right).1

theorem rejection {file : CodeImage.File} {i : Nat}
    (listed : CredentialBinding.Uses u.events i ∨ i ∈ u.idle)
    (bad : ¬ Safe u.population i u.codecs u.texts (raw file assets h plan fmt u |>.map Prod.snd).flatten) :
    publish file assets h plan fmt u = none := by
  cases result : publish file assets h plan fmt u with
  | none => rfl
  | some out =>
    obtain ⟨eq,_,safe⟩ := emitted result
    exact (bad (eq ▸ safe i listed)).elim

end SoraSwap.CodeOperatorOutput
