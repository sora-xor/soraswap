/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CallBudget

/-!
Decisions made before a browser mutation reaches the detached signer.
The deployment URL is absent, rejected by the deployment checks, or
successfully parsed. CredentialRoute also classifies a missing signer
endpoint with configured Basic Auth as invalid before selection.
The signer endpoint comes from a validated client.
Take string normalization, parsing, filesystem discovery and diagnostics
as inputs. Public deployment checks run at startup, flags are read again
on each request. Neither proves permission from an individual browser user.
-/
namespace SoraSwap.MutationConsent
open Privacy Privacy.Source

abbrev Flags := String → Option String

structure Endpoint where
  url : String
  origin : String
  deriving DecidableEq

inductive Deployment
  | missing
  | invalid
  | valid (endpoint : Endpoint)
  deriving DecidableEq

namespace Projection

def production := "SORASWAP_ALLOW_PRODUCTION_MUTATIONS"
def testnet := "SORASWAP_ALLOW_TESTNET_MUTATIONS"

def publicName (name : String) := name == "testnet" || name == "production"

def permits (flags : Flags) (normalized : String) : Bool :=
  if normalized == "local" then true
  else if publicName normalized then
    let flag := if normalized == "production" then production else testnet
    flags flag == some "1"
  else true

def issues (norm : String → String) (flags : Flags) (diagnose : String → List String)
    (names : List String) : List String :=
  names.flatMap fun name =>
    if publicName name && permits flags (norm name) then diagnose name else []

def select (deployment : Deployment) (signer : Option Endpoint) : Option Endpoint :=
  match deployment with
  | .missing => signer
  | .invalid => none
  | .valid deployed =>
    match signer with
    | none => some deployed
    | some configured => if deployed.origin != configured.origin then none else some deployed

def dispatch (norm : String → String) (flags : Flags) (deployment : Deployment)
    (signer : Option Endpoint) (scope : Scope) : Option Endpoint :=
  match scope.caller with
  | .shell .. => none
  | .browser _ => do
    let url ← select deployment signer
    guard (scope.requestedEnv != "" && scope.entry)
    guard (permits flags (norm scope.requestedEnv))
    return url

end Projection
open Projection

def Consent (flags : Flags) (name : String) :=
  (name = "production" → flags production = some "1") ∧
  (name = "testnet" → flags testnet = some "1")

theorem permitted (flags : Flags) (name : String) :
    permits flags name ↔ Consent flags name := by
  by_cases p : name = "production"
  · subst name
    simp [permits, Consent, publicName]
  by_cases t : name = "testnet"
  · subst name
    simp [permits, Consent, publicName]
  simp [permits, Consent, publicName, p, t]

/-- Public labels are checked exactly at startup. Denials do not require
    valid deployment evidence for read-only use. -/
theorem startup (norm : String → String) (flags : Flags)
    (diagnose : String → List String) (names : List String) :
    issues norm flags diagnose names = [] ↔
      ∀ name ∈ names, publicName name → Consent flags (norm name) → diagnose name = [] := by
  simp [issues, List.flatMap_eq_nil_iff, ite_eq_right_iff, permitted, and_imp]

def Selected (dep : Deployment) (signer : Option Endpoint) (url : Endpoint) :=
  (dep = .missing ∧ signer = some url) ∨
  (dep = .valid url ∧ ∀ cfg, signer = some cfg → url.origin = cfg.origin)

theorem route (dep : Deployment) (signer : Option Endpoint) (url : Endpoint) :
    select dep signer = some url ↔ Selected dep signer url := by
  cases dep <;> cases signer <;> simp [select, Selected] <;> grind

variable {norm : String → String} {flags : Flags} {dep : Deployment}
  {signer : Option Endpoint} {url : Endpoint} {scope : Scope}

def Allowed (norm : String → String) (flags : Flags) (dep : Deployment)
    (signer : Option Endpoint) (scope : Scope) (url : Endpoint) :=
  (∃ explicit, scope.caller = .browser explicit) ∧ Selected dep signer url ∧
  scope.requestedEnv ≠ "" ∧ scope.Bound ∧ Consent flags (norm scope.requestedEnv)

theorem dispatched :
    dispatch norm flags dep signer scope = some url ↔ Allowed norm flags dep signer scope url := by
  unfold Allowed
  cases hc : scope.caller <;>
    simp [dispatch, hc, ← route, ← entry_binding, ← permitted, guard, Option.bind_eq_bind] <;>
    cases hs : select dep signer <;> simp [failure, Alternative.failure] <;> grind

theorem configured_origin {cfg : Endpoint}
    (ok : dispatch norm flags dep (some cfg) scope = some url) : url.origin = cfg.origin := by
  rcases (dispatched.mp ok).2.1 with ⟨_, h⟩ | ⟨_, same⟩
  · rw [Option.some.inj h]
  · exact same _ rfl

/-- If a listed public environment was enabled when the server started,
    a dispatched call implies no startup issues for that environment.
    The other environment's flag can vary independently. -/
theorem listed {bootFlags : Flags} {names : List String} {diagnose : String → List String}
    (startupOK : issues norm bootFlags diagnose names = [])
    (listed : scope.requestedEnv ∈ names) (pub : publicName scope.requestedEnv)
    (unchanged : permits bootFlags (norm scope.requestedEnv) = permits flags (norm scope.requestedEnv))
    (ok : dispatch norm flags dep signer scope = some url) :
    diagnose scope.requestedEnv = [] := by
  apply (startup ..).mp startupOK _ listed pub
  rw [← permitted, unchanged, permitted]
  exact (dispatched.mp ok).2.2.2.2

variable {digest : List UInt8 → List UInt8} {d : Draft}

def reachesKey (norm : String → String) (flags : Flags) (dep : Deployment)
    (signer : Option Endpoint) (digest : List UInt8 → List UInt8) (d : Draft) : Option Endpoint := do
  let url ← dispatch norm flags dep signer d.scope
  guard (reaches (passed digest d) .sign stages)
  return url

theorem key_iff : reachesKey norm flags dep signer digest d = some url ↔
    Allowed norm flags dep signer d.scope url ∧ reaches (passed digest d) .sign stages := by
  rw [← dispatched]
  cases h : dispatch norm flags dep signer d.scope <;>
    simp [reachesKey, h, guard, failure, Alternative.failure] <;> grind

theorem signing (used : reachesKey norm flags dep signer digest d = some url) :
    Allowed norm flags dep signer d.scope url ∧ d.initialAccount = d.scope.account ∧
    d.outbound = d.scope.account ∧ d.signingMessage = digest d.payload ∧
    d.localIntentVerified ∧ d.beforeSign < d.expires := by
  obtain ⟨allowed, ok⟩ := key_iff.mp used
  obtain ⟨_, _, msg, _, _, localOK, live, _, _, initial, out⟩ := (reaches_signing ..).mp ok
  exact ⟨allowed, initial, out, msg, localOK, live⟩

/-- For a canonical public name present when the service started, tie
    actual key use to the exact process flag and the startup diagnostics.
    No freshness of evidence after startup follows from this result. -/
theorem public_signing {bootFlags : Flags} {names : List String} {diagnose : String → List String}
    (boot : issues norm bootFlags diagnose names = [])
    (present : d.scope.requestedEnv ∈ names)
    (pub : d.scope.requestedEnv = "production" ∨ d.scope.requestedEnv = "testnet")
    (canonical : norm d.scope.requestedEnv = d.scope.requestedEnv)
    (stable : permits bootFlags d.scope.requestedEnv = permits flags d.scope.requestedEnv)
    (used : reachesKey norm flags dep signer digest d = some url) :
    diagnose d.scope.requestedEnv = [] ∧
    (d.scope.requestedEnv = "production" → flags "SORASWAP_ALLOW_PRODUCTION_MUTATIONS" = some "1") ∧
    (d.scope.requestedEnv = "testnet" → flags "SORASWAP_ALLOW_TESTNET_MUTATIONS" = some "1") ∧
    d.scope.signerEnv = d.scope.requestedEnv ∧ d.outbound = d.scope.account := by
  obtain ⟨allowed, _, out, _⟩ := signing used
  obtain ⟨_, _, _, bound, consent⟩ := allowed
  rw [canonical] at consent
  have label : publicName d.scope.requestedEnv := by
    rcases pub with p | t <;> simp [publicName, *]
  have clean := listed boot present label (by rw [canonical, stable])
    (dispatched.mpr (key_iff.mp used).1)
  exact ⟨clean, consent.1, consent.2, bound.2.2.2.2.2.1.symm, out⟩

theorem estimated {target : CallBudget.Target} {rs : List CallBudget.Reply}
    {created : Nat} {s : CallBudget.Stable}
    (used : reachesKey norm flags dep signer digest
      (CallBudget.checkedDraft d target rs created s) = some url) :
    Allowed norm flags dep signer d.scope url ∧ CallBudget.Bound target rs created s ∧
    d.beforeSign < s.created + s.ttl ∧ d.localIntentVerified ∧
    d.outbound = d.scope.account ∧ d.signingMessage = digest d.payload := by
  obtain ⟨allowed, ok⟩ := key_iff.mp used
  obtain ⟨bound, _, live, intent, account, message⟩ := CallBudget.signing ok
  exact ⟨allowed, bound, live, intent, account, message⟩

/-- A flag missing or set to any other value rules out transaction
    signing across arbitrarily interleaved matching requests. -/
theorem disabled {name : String} {attempts : List (Deployment × Option Endpoint × Draft)}
    (off : ¬ Consent flags name) :
    (attempts.filterMap fun (deployment, cfg, draft) =>
      if norm draft.scope.requestedEnv == name then reachesKey norm flags deployment cfg digest draft
      else none) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro endpoint member
  obtain ⟨⟨deployment, cfg, draft⟩, _, h⟩ := List.mem_filterMap.mp member
  simp only at h
  split at h
  · rename_i eq
    rw [← beq_iff_eq.mp eq] at off
    exact off (signing h).1.2.2.2.2
  · contradiction

end SoraSwap.MutationConsent
