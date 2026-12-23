/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QuantityOrigin
import SoraSwap.QuantityPrivacy

/-! Compute each expected authority digest from independently supplied
native account bytes. A contract subject can differ both from the browser
signer and from the wallet charged. The purpose commitment is a separate
input, selected from trusted execution policy. -/
namespace SoraSwap.QuantityAuthority
open StateRoot (Bytes Word)
open QuantityCoverage (Authority Evidence Verified)
open QuantitySource (Entry Plan)
open QuantityFact (Grant)
open MultiSigner (Directory Step events)
open SignerTimeline (Population)
open SharedObserver (Before)
open CanonicalRequest (Request)
open KeyedWorld (World)

structure Authorization where
  account : Bytes
  purpose : Word

def frame (account : Bytes) := StateRoot.utf8 "iroha:fastpq:v1:authority|" ++ account
def digest (account : Bytes) := (StateRoot.hash (frame account)).val
def grant (a : Authorization) : Grant := ⟨digest a.account,a.purpose.val⟩

structure Policy where
  route : QuantitySource.Route
  roots : Option QuantitySource.Commitments
  permissions : List Authorization
  header : Option Word
  ordinals : List Nat

def Policy.plan (p : Policy) : Plan :=
  ⟨p.route,p.roots,p.permissions.map grant,p.header,p.ordinals⟩

abbrev Rules := Nat → Request → Option Policy

def plans (rules : Rules) : QuantitySource.Directory :=
  fun k req => (rules k req).map Policy.plan

variable {rules : Rules} {k j : Nat} {req : Request} {p : Plan} {g : Grant}

theorem selected (mapped : plans rules k req = some p) (hit : p.grants[j]? = some g) :
    ∃ policy a, rules k req = some policy ∧ policy.permissions[j]? = some a ∧
      g.authority = digest a.account ∧ g.context = a.purpose.val := by
  obtain ⟨policy,yes,rfl⟩ := Option.map_eq_some_iff.mp mapped
  rw [Policy.plan] at hit
  change (policy.permissions.map grant)[j]? = some g at hit
  rw [List.getElem?_map] at hit
  obtain ⟨a,atIndex,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨policy,a,yes,atIndex,rfl,rfl⟩

theorem unique {x y : Authorization} (same : grant x = grant y)
    (bound : StateRoot.hash (frame x.account) = StateRoot.hash (frame y.account) →
      frame x.account = frame y.account) : x = y := by
  have inputs := bound (Subtype.ext (congrArg Grant.authority same))
  have accounts := List.append_cancel_left inputs
  have purposes : x.purpose = y.purpose := Subtype.ext (congrArg Grant.context same)
  cases x
  cases y
  cases accounts
  cases purposes
  rfl

variable {n : Nat} {pop : Population}
  {auth : Authority} {pin : KeyedReceipt.Pin} {entries : List AssetAccess.Entry}
  {users : Directory} {r : AssetEmission.Rules n} {d : EventIdentity.Index n}
  {derive : CredentialBinding.Derive} {s : Ledger.State n} {xs : List (Step pop n)}
  {allow : EffectAudit.Permits n} {e : Evidence} {u v : World} {actual : List Bytes}

/-- The original is authorized at precisely this ordinal of the request's
plan, even when another call effects the same payment. The signer remains
protected at every prefix of the modeled observation history. -/
theorem authorized
    (pass : Verified auth pin entries users r d derive s xs allow (plans rules) e u v actual)
    {i : Nat} {y : Entry} {raw : QuantityFact.Fact Bytes}
    (atCall : e.source[i]? = some y) (atEffect : y.effects[j]? = some raw) :
    ∃ l x tail signer request policy a,
      xs = l ++ .invoke x :: tail ∧ QuantityCoverage.Joint auth e pin pop.fields i x y ∧
      x.tag = some (signer,request) ∧ SpendAudit.Origin signer l request ∧
      allow signer request.val = some x.inv.ops ∧ rules signer request.val = some policy ∧
      policy.permissions[j]? = some a ∧ raw.grant.authority = digest a.account ∧
      raw.grant.context = a.purpose.val ∧
      ∀ t, ¬ Before (events xs) t (.key signer) ∧
        ¬ ∀ m, Before (events xs) t (.signature signer m) := by
  obtain ⟨l,x,tail,_,_,signer,request,_,_,_,_,_,_,part,_,_,joint,_,tag,permitted,
    plan,origin,_,_,_,_,paid⟩ := QuantityOrigin.recover pass atCall atEffect
  obtain ⟨policy,a,chosen,position,authority,purpose⟩ := selected plan paid.authorized
  exact ⟨l,x,tail,signer,request,policy,a,part,joint,tag,origin,permitted,chosen,
    position,authority,purpose,fun t => pass.events.credentials.1.1 t signer rfl⟩

theorem hidden
    (pass : Verified auth pin entries users r d derive s xs allow (plans rules) e u v actual)
    (t : Nat) {item : SignerIsolation.Item}
    (secret : CredentialGuard.Contains pop CredentialGuard.allUsers item) :
    ¬ Before (events xs) t item :=
  CredentialGuard.hidden pass.events.credentials.1 t secret

end SoraSwap.QuantityAuthority
