/- SPDX-License-Identifier: Apache-2.0 -/
import C10GrantPayment
import SoraSwap.LifeReverse

/-! Starting with the physical token inventory, recover the unique
creating payment-free registration, approved owner and deployed writer.
A later monetary operation uses the very same creation record. -/
namespace LifeRegistration
open SoraSwap
open GrantRecord (Env Tx Result)
open GrantReview (Verified Site)
open GrantWriter (Point)
open StateRoot (Bytes)
open KeyedWorld (World)
open LifeRun (Row issue)
open LifeCoverage (context rows)
open LifeOnce (births)
open QuantityCoverage (Authority)
open QuantitySource (Entry)
open PurposePlan (Policy)
open PurposeContract (Data)
open PurposeCoverage (Batch)
open SignerTimeline (Population)
open Ledger (Op State)
open NativeProgram (Store)
open MultiSigner (Call Step ledger)
open CodeC10HostQueue (Input)

variable {n : Nat} {pop : Population}

def Explained (env : Env n) (c : Data pop n) (jobs : List (Tx n)) (auth : Authority)
    (key token : Bytes) (a : Row) (t : Nat) :=
  ∃ (l : List (Step pop n)) (x : Call n) (tail : List (Step pop n)) (result : State n) (left right : List (Op n))
    (asset : Ledger.Asset) (y : Entry) (policy : Policy) (h : Input n) (tx : Tx n)
    (s u : Store) (z : Result n) (p : Point n) (stored : Bytes),
    c.xs = l ++ .invoke x :: tail ∧
    Ledger.run x.inv.auth (ledger c.s l) x.inv.ops = some result ∧
    x.inv.ops = left ++ ⟨asset,.registerOnce⟩ :: right ∧
    c.r.keys.definition asset = key ∧
    a = ⟨y.index,y.identity,left.length,key,.birth t⟩ ∧
    Batch auth c.pin c.r c.derive c.s l c.allow c.rules c.e a.batch x y policy ∧
    Site env c jobs a.batch x left ⟨asset,.registerOnce⟩ right h (GrantAddress.account p.leaf.address)
      tx s u z p ∧
    GrantLayout.Covered env c asset ∧
    LifeHistory.Birth c env.clock a.batch left.length (QuantityTape.registrations left) y policy key t ∧
    issue (context c env.clock) a t = token ∧
    c.e.tables.initial.assets.image key = none ∧ c.e.tables.final.assets.image key = some stored ∧
    PurposeHost.owner key (c.r.registration asset) = some (GrantAddress.account p.leaf.address) ∧
    PurposeHost.owner key stored = some (GrantAddress.account p.leaf.address) ∧
    p.leaf.auth = .permission "AssetOps"

variable {env : Env n} {c : Data pop n} {jobs : List (Tx n)} {w v : Store} {auth : Authority}
  {first last : World} {actual : List Bytes} {key token : Bytes} {a : Row} {t : Nat}

theorem explain (pass : Verified env c jobs w v auth first last actual)
    (mem : a ∈ rows c env.clock) (birth : a.action = .birth t)
    (name : a.key = key) (issued : issue (context c env.clock) a t = token) :
    Explained env c jobs auth key token a t := by
  obtain ⟨i,x,y,tr,left,right,asset,hit,source,_,ops,pair,_⟩ :=
    LifeReverse.birth pass.lifecycle mem birth
  obtain ⟨l,tail,result,part,index,ran,_⟩ := QuantityOrigin.occurrence hit
  obtain ⟨e,policy,h,tx,s,u,z,p,stored,batch,site,layout,⟨time,record⟩,_,old,new,holder,owner⟩ :=
    GrantPayment.registered pass part ran ops
  subst i
  have eq := Option.some.inj (batch.source.symm.trans source)
  subst e
  have idx := pass.checked.accepted.original.quantities.order.position _ _ source
  have unique := record.unique
  have member : (a,t) ∈ births a.key (rows c env.clock) :=
    List.mem_filterMap.mpr ⟨a,mem,by simp [birth]⟩
  subst key
  subst a
  rw [unique,List.mem_singleton] at member
  have same : t = time := (Prod.mk.inj member).2
  subst time
  have permission := (GrantWriter.issuance site.issued site.native (by intro eq; contradiction)).1
  refine ⟨l,x,tail,result,left,right,asset,y,policy,h,tx,s,u,z,p,stored,part,ran,ops,
    rfl,rfl,?_,?_,layout,?_,issued,old,new,holder,owner,permission⟩
  · simp only [idx]; exact batch
  · simp only [idx]; exact site
  · simp only [idx]; exact record

theorem newToken (pass : Verified env c jobs w v auth first last actual)
    (initial : c.e.tokens.initial.image key = none)
    (final : c.e.tokens.final.image key = some token) :
    ∃ a t, births key (rows c env.clock) = [(a,t)] ∧ Explained env c jobs auth key token a t := by
  obtain ⟨l,a,t,r,place,name,action,eq,unique⟩ := LifeCoverage.complete pass.lifecycle initial final
  exact ⟨a,t,unique,explain pass (by rw [place]; simp) action name eq⟩

theorem newDefinition (pass : Verified env c jobs w v auth first last actual)
    (initial : c.e.tables.initial.assets.image key = none)
    {stored : Bytes} (final : c.e.tables.final.assets.image key = some stored) :
    ∃ token a t, c.e.tokens.final.image key = some token ∧
      births key (rows c env.clock) = [(a,t)] ∧ Explained env c jobs auth key token a t := by
  obtain ⟨token,present,_⟩ := (LifeCodec.linked pass.lifecycle.closing key).mp ⟨stored,final⟩
  have absent : c.e.tokens.initial.image key = none := by
    cases prior : c.e.tokens.initial.image key with
    | none => rfl
    | some v =>
      obtain ⟨_,old⟩ := (LifeCodec.linked pass.lifecycle.opening key).mpr
        ⟨v,prior,LifeCodec.wellFormed pass.lifecycle.opening prior⟩
      rw [initial] at old; contradiction
  obtain ⟨a,t,only,origin⟩ := newToken pass absent present
  exact ⟨token,a,t,present,only,origin⟩

end LifeRegistration

open Lean in
run_elab do
  for name in #[
      `LifeRegistration.explain,
      `LifeRegistration.newToken,
      `LifeRegistration.newDefinition] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
