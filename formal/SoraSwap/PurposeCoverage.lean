/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PurposePlan

/-! Combine approved ordinary-purpose preimages with the same certified
transaction, event, lifecycle and quantity evidence. The policy owner is
separate from the native reader. -/
namespace SoraSwap.PurposeCoverage
open StateRoot (Bytes)
open KeyedReceipt (Pin)
open KeyedWorld (World)
open QuantityCoverage (Authority Evidence Authentic Joint)
open QuantitySource (Entry)
open MultiSigner (Step Directory Call ledger)
open SignerTimeline (Population)
open SignerAudit (inputs)
open Ledger (State)
open AssetEmission (Rules)
open EventIdentity (Index)
open EffectAudit (Permits batches)
open PurposePlan (Policy plans aligned)

variable {n : Nat} {pop : Population}

def review (pin : Pin) (users : Directory) (r : Rules n) (d : Index n)
    (derive : CredentialBinding.Derive) (s : State n) (xs : List (Step pop n))
    (allow : Permits n) (rules : PurposePlan.Rules) (e : Evidence) :=
  QuantityCoverage.review pin users r d derive s xs allow (plans rules) e &&
    aligned rules (batches s (inputs xs)) e.source

structure Verified (auth : Authority) (pin : Pin) (entries : List AssetAccess.Entry)
    (users : Directory) (r : Rules n) (d : Index n) (derive : CredentialBinding.Derive)
    (s : State n) (xs : List (Step pop n)) (allow : Permits n) (rules : PurposePlan.Rules)
    (e : Evidence) (u v : World) (actual : List Bytes) : Prop where
  quantities : QuantityCoverage.Verified auth pin entries users r d derive s xs allow
    (plans rules) e u v actual
  groups : aligned rules (batches s (inputs xs)) e.source = true

structure Batch (auth : Authority) (pin : Pin) (r : Rules n)
    (derive : CredentialBinding.Derive) (s : State n) (l : List (Step pop n))
    (allow : Permits n) (rules : PurposePlan.Rules) (e : Evidence)
    (i : Nat) (x : Call n) (y : Entry) (p : Policy) : Prop where
  index : (batches s (inputs l)).length = i
  source : e.source[i]? = some y
  joint : Joint auth e pin pop.fields i x y
  posted : KeyedJournal.Posted (e.transactions.source auth.toAuthority) pin e.cut
    e.transactions.records derive s l x allow
  approved : ∃ k req, x.tag = some (k,req) ∧ allow k req.val = some x.inv.ops ∧
    rules k req.val = some p ∧ SpendAudit.Origin k l req
  tape : QuantityTape.check pin.network r.keys e.tokens p.authorities.plan y x.inv.auth
    (ledger s l) x.inv.ops = true
  purposes : PurposeGroup.check p.instructions y.effects = true

variable {auth : Authority} {pin : Pin} {entries : List AssetAccess.Entry} {users : Directory}
  {r : Rules n} {d : Index n} {derive : CredentialBinding.Derive} {s t : State n}
  {xs l tail : List (Step pop n)} {allow : Permits n} {rules : PurposePlan.Rules}
  {e : Evidence} {u v : World} {actual : List Bytes} {x : Call n}
  {i : Nat} {y : Entry}

theorem checked (approved : AssetAccess.approved entries)
    (mapped : AssetTrace.Mapped entries (MultiSigner.invocations xs))
    (backed : Ledger.Backed s) (native : Authentic auth e actual u v)
    (ok : review pin users r d derive s xs allow rules e = true) :
    Verified auth pin entries users r d derive s xs allow rules e u v actual := by
  obtain ⟨quantity,groups⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨QuantityCoverage.checked approved mapped backed native quantity,groups⟩

theorem signed (pass : Verified auth pin entries users r d derive s xs allow rules e u v actual)
    (part : xs = l ++ .invoke x :: tail)
    (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t) (active : x.inv.ops ≠ []) :
    let i := (batches s (inputs l)).length
    ∃ y p, Batch auth pin r derive s l allow rules e i x y p := by
  obtain ⟨hit,w,plan,source,approved,body⟩ := QuantityChain.atCall pass.quantities.chain part ran active
  obtain ⟨k,req,tag,permit,origin,_⟩ := pass.quantities.events.signed.origin _ _ _ _ part ran active
  obtain ⟨p,selected,compiled,group⟩ := PurposePlan.policy pass.groups hit source tag
  simp only [QuantitySource.approved,tag,Option.bind_some,compiled,Option.some.injEq] at approved
  cases approved
  exact ⟨w,p,rfl,source,pass.quantities.joint _ _ _ hit source,
    pass.quantities.events.confirmed _ _ _ _ part ran active,⟨k,req,tag,permit,selected,origin⟩,
    body,group⟩

theorem recover (pass : Verified auth pin entries users r d derive s xs allow rules e u v actual)
    (atCall : e.source[i]? = some y) :
    ∃ l x tail t p, xs = l ++ .invoke x :: tail ∧
      Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t ∧ x.inv.ops ≠ [] ∧
      Batch auth pin r derive s l allow rules e i x y p := by
  obtain ⟨w,_,hit,_⟩ := QuantityChain.all pass.quantities.chain atCall
  obtain ⟨before,after,finish,part,idx,ran,active⟩ := QuantityOrigin.occurrence hit
  obtain ⟨entry,policy,batch⟩ := signed pass part ran active
  rw [idx] at batch
  cases Option.some.inj (batch.source.symm.trans atCall)
  exact ⟨before,w,after,finish,policy,part,ran,active,batch⟩

end SoraSwap.PurposeCoverage
