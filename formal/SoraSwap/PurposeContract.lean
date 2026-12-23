/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PurposeHost
import SoraSwap.PurposeIssuer

/-! Strict principal contract mode. Require a host instruction for each
operation and a direct authorization for each monetary effect, replaying
the policy state for issuance closes. The host directory and the origin
of host inputs are independent trust inputs. -/
namespace SoraSwap.PurposeContract
open StateRoot (Bytes)
open KeyedReceipt (Pin)
open KeyedWorld (World)
open QuantityCoverage (Authority Evidence Authentic)
open QuantitySource (Entry)
open QuantityChain (advance)
open MultiSigner (Call Step ledger)
open SignerTimeline (Population)
open Ledger (State commit)
open EffectAudit (batches Permits)
open SignerAudit (inputs)
open PurposeHost (Directory)
open PurposePlan (Rules Policy lookup)
open CodeC10HostQueue (Input)

variable {n : Nat} {pop : Population}

def aligned (d : Directory) (r : AssetEmission.Rules n) (rules : Rules) (s : State n) :
    List (Call n) → List (List (Input n)) → Bool
  | [],[] => true
  | x :: bs,is :: rest =>
    match lookup rules x with
    | none => false
    | some p =>
      PurposeHost.check d r is x.inv.ops p.instructions &&
      PurposeIssuer.check r x.inv.auth p.instructions s 0 x.inv.ops &&
      aligned d r rules (commit x.inv.auth s x.inv.ops) bs rest
  | _,_ => false

structure Data (pop : Population) (n : Nat) where
  pin : Pin
  users : MultiSigner.Directory
  r : AssetEmission.Rules n
  d : EventIdentity.Index n
  derive : CredentialBinding.Derive
  s : State n
  xs : List (Step pop n)
  allow : Permits n
  rules : Rules
  e : Evidence
  directory : Directory
  hosts : List (List (Input n))

def review (c : Data pop n) :=
  PurposeCoverage.review c.pin c.users c.r c.d c.derive c.s c.xs c.allow c.rules c.e &&
  aligned c.directory c.r c.rules c.s (batches c.s (inputs c.xs)) c.hosts

structure Verified (c : Data pop n) (auth : Authority) (entries : List AssetAccess.Entry)
    (u v : World) (actual : List Bytes) : Prop where
  original : PurposeCoverage.Verified auth c.pin entries c.users c.r c.d c.derive c.s
    c.xs c.allow c.rules c.e u v actual
  host : aligned c.directory c.r c.rules c.s (batches c.s (inputs c.xs)) c.hosts = true

variable {c : Data pop n} {auth : Authority} {entries : List AssetAccess.Entry}
  {u v : World} {actual : List Bytes} {x : Call n} {l tail : List (Step pop n)}
  {p : Policy} {i : Nat} {y : Entry} {s t : State n}

theorem checked (approved : AssetAccess.approved entries)
    (mapped : AssetTrace.Mapped entries (MultiSigner.invocations c.xs))
    (backed : Ledger.Backed c.s) (native : Authentic auth c.e actual u v)
    (ok : review c = true) : Verified c auth entries u v actual := by
  obtain ⟨original,host⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨PurposeCoverage.checked approved mapped backed native original,host⟩

theorem locate {d : Directory} {r : AssetEmission.Rules n} {rules : Rules}
    {before after : List (Call n)} {es : List (List (Input n))}
    (ok : aligned d r rules s (before ++ x :: after) es = true) :
    ∃ is policy, es[before.length]? = some is ∧ lookup rules x = some policy ∧
      PurposeHost.check d r is x.inv.ops policy.instructions = true ∧
      PurposeIssuer.check r x.inv.auth policy.instructions (advance s before) 0 x.inv.ops = true := by
  induction before generalizing s es with
  | nil =>
    cases es with
    | nil => contradiction
    | cons e es =>
      simp only [List.nil_append,aligned] at ok
      split at ok <;> try contradiction
      exact ⟨e,_,rfl,by assumption,Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1⟩
  | cons w rest ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      simp only [List.cons_append,aligned] at ok
      split at ok <;> try contradiction
      obtain ⟨a,b,hit,tag,body⟩ := ih (Bool.and_eq_true_iff.mp ok).2
      exact ⟨a,b,hit,tag,body⟩

theorem atBatch (pass : Verified c auth entries u v actual)
    (part : c.xs = l ++ .invoke x :: tail)
    (ran : Ledger.run x.inv.auth (ledger c.s l) x.inv.ops = some t) (active : x.inv.ops ≠ [])
    (batch : PurposeCoverage.Batch auth c.pin c.r c.derive c.s l c.allow c.rules c.e i x y p) :
    ∃ is, c.hosts[i]? = some is ∧ PurposeHost.check c.directory c.r is x.inv.ops p.instructions = true ∧
      PurposeIssuer.check c.r x.inv.auth p.instructions (ledger c.s l) 0 x.inv.ops = true := by
  have alignedHosts := pass.host
  rw [QuantityChain.split part ran active] at alignedHosts
  obtain ⟨is,b,hit,tag,host,issuer⟩ := locate alignedHosts
  obtain ⟨k,req,signed,_,policy,_⟩ := batch.approved
  simp only [lookup,signed,Option.bind_some,policy,Option.some.injEq] at tag
  cases tag
  rw [batch.index] at hit
  rw [QuantityChain.state] at issuer
  exact ⟨is,hit,host,issuer⟩

end SoraSwap.PurposeContract
