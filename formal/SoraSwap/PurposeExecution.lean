/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PurposeContract

/-! Relate the exact host input and signed operation to the native statement
and the independently recovered event group, in both directions. The host
position counts registration as well. The payment ordinal skips it. -/
namespace SoraSwap.PurposeExecution
open StateRoot (Bytes)
open KeyedWorld (World)
open QuantityCoverage (Authority)
open QuantitySource (Entry)
open QuantityFact (Fact monetary)
open QuantityTape (count)
open MultiSigner (Call Step ledger)
open SignerTimeline (Population)
open Ledger (State Op)
open PurposeContract (Data Verified atBatch)
open PurposeCoverage (Batch)
open PurposePlan (Policy)
open PurposeFrames (Instruction)
open CodeC10HostQueue (Input)

variable {n : Nat} {pop : Population}

structure Payment (c : Data pop n) (p : Policy) (y : Entry) (actual : List Bytes)
    (i h j : Nat) (a z : State n) (o : Op n) (raw : Fact Bytes) (f : Fact Nat)
    (is : List (Input n)) (host : Input n) (x : Instruction) : Prop where
  inputs : c.hosts[i]? = some is
  location : is[h]? = some host
  approved : p.instructions[j]? = some x
  source : PurposeHost.Bound c.directory host o x.subject
  valid : PurposeFrames.valid x = true
  arguments : PurposeHost.exactMatch c.r.keys o x = true
  effect : PurposeLink.Movement c.r c.e p y a z o j raw f
  part : PurposeEffect.parts x = [PurposeEffect.extract raw]
  authority : raw.grant.authority = QuantityAuthority.digest x.subject
  context : raw.grant.context = (PurposeFrames.purpose x).val
  issuance : PurposeIssuer.closes a o = true → x.subject = c.r.issuer o.asset
  events : ∃ m pos, EventLink.Recorded actual pos (AssetEmission.group c.r m a z o)
  backed : Ledger.Backed a ∧ Ledger.Backed z

variable {c : Data pop n} {auth : Authority} {entries : List AssetAccess.Entry}
  {u v : World} {actual : List Bytes} {x : Call n} {l tail : List (Step pop n)}
  {p : Policy} {i j : Nat} {y : Entry} {t a z : State n} {o : Op n}
  {left right : List (Op n)} {raw : Fact Bytes} {f : Fact Nat}

theorem join (pass : Verified c auth entries u v actual)
    (part : c.xs = l ++ .invoke x :: tail)
    (ran : Ledger.run x.inv.auth (ledger c.s l) x.inv.ops = some t)
    (batch : Batch auth c.pin c.r c.derive c.s l c.allow c.rules c.e i x y p)
    (ops : x.inv.ops = left ++ o :: right) (paid : monetary o = true)
    (prior : Ledger.run x.inv.auth (ledger c.s l) left = some a)
    (step : Ledger.step x.inv.auth a o = some z)
    (effect : PurposeLink.Movement c.r c.e p y a z o (count left) raw f) :
    ∃ is host instr, Payment c p y actual i left.length (count left) a z o raw f is host instr := by
  obtain ⟨is,hit,checked,closed⟩ := atBatch pass part ran (by simp [ops]) batch
  rw [ops] at checked closed
  obtain ⟨host,instr,idx,seen,frame,valid,args⟩ := PurposeHost.payment checked paid
  obtain ⟨leg,account,context⟩ := PurposeIssuer.direct (PurposeHost.single checked)
    batch.purposes seen effect.original.effect
  obtain ⟨_,_,_,_,_,b,w,m,pos,_,_,_,_,_,first,second,pre,post,_,_,events⟩ :=
    QuantityLink.signed pass.original.quantities part ran ops
  cases Option.some.inj (first.symm.trans prior)
  cases Option.some.inj (second.symm.trans step)
  exact ⟨is,host,instr,hit,idx,seen,frame,valid,args,effect,leg,account,context,
    fun h => PurposeIssuer.position closed prior h seen,⟨m,pos,events⟩,pre,post⟩

theorem original (pass : Verified c auth entries u v actual)
    (atCall : c.e.source[i]? = some y) (hit : y.effects[j]? = some raw) :
    ∃ l x tail t p left o right a z f is host instr,
      c.xs = l ++ .invoke x :: tail ∧ Ledger.run x.inv.auth (ledger c.s l) x.inv.ops = some t ∧
      Batch auth c.pin c.r c.derive c.s l c.allow c.rules c.e i x y p ∧
      x.inv.ops = left ++ o :: right ∧ monetary o = true ∧ count left = j ∧
      Ledger.run x.inv.auth (ledger c.s l) left = some a ∧ Ledger.step x.inv.auth a o = some z ∧
      Payment c p y actual i left.length j a z o raw f is host instr := by
  obtain ⟨before,w,after,finish,policy,ls,op,rs,b,g,fact,part,ran,batch,ops,paid,pos,prior,step,move⟩ :=
    PurposeLink.original pass.original atCall hit
  subst j
  obtain ⟨is,host,instr,linked⟩ := join pass part ran batch ops paid prior step move
  exact ⟨before,w,after,finish,policy,ls,op,rs,b,g,fact,is,host,instr,part,ran,batch,ops,paid,
    rfl,prior,step,linked⟩

theorem signed (pass : Verified c auth entries u v actual)
    (part : c.xs = l ++ .invoke x :: tail)
    (ran : Ledger.run x.inv.auth (ledger c.s l) x.inv.ops = some t)
    (ops : x.inv.ops = left ++ o :: right) (paid : monetary o = true) :
    let idx := (EffectAudit.batches c.s (SignerAudit.inputs l)).length
    ∃ y p a z raw f is host instr,
      Batch auth c.pin c.r c.derive c.s l c.allow c.rules c.e idx x y p ∧
      Ledger.run x.inv.auth (ledger c.s l) left = some a ∧ Ledger.step x.inv.auth a o = some z ∧
      Payment c p y actual idx left.length (count left) a z o raw f is host instr := by
  obtain ⟨entry,policy,batch⟩ := PurposeCoverage.signed pass.original part ran (by simp [ops])
  obtain ⟨b,g,effect,fact,prior,step,move⟩ := PurposeLink.position batch ops paid
  obtain ⟨is,host,instr,linked⟩ := join pass part ran batch ops paid prior step move
  exact ⟨entry,policy,b,g,effect,fact,is,host,instr,batch,prior,step,linked⟩

theorem registered {asset : Ledger.Asset} (pass : Verified c auth entries u v actual)
    (part : c.xs = l ++ .invoke x :: tail)
    (ran : Ledger.run x.inv.auth (ledger c.s l) x.inv.ops = some t)
    (ops : x.inv.ops = left ++ ⟨asset,.registerOnce⟩ :: right) :
    let idx := (EffectAudit.batches c.s (SignerAudit.inputs l)).length
    let id := c.r.keys.definition asset
    ∃ y p is host subject stored,
      Batch auth c.pin c.r c.derive c.s l c.allow c.rules c.e idx x y p ∧
      c.hosts[idx]? = some is ∧ is[left.length]? = some host ∧
      PurposeHost.Bound c.directory host ⟨asset,.registerOnce⟩ subject ∧
      QuantityLifecycle.Installed c.pin.network p.authorities.plan y c.e.tokens id
        (QuantityTape.registrations left) ∧
      c.e.tables.initial.assets.image id = none ∧
      PurposeHost.owner id (c.r.registration asset) = some subject ∧
      c.e.tables.final.assets.image id = some stored ∧ PurposeHost.owner id stored = some subject := by
  obtain ⟨entry,policy,batch⟩ := PurposeCoverage.signed pass.original part ran (by simp [ops])
  obtain ⟨is,hit,checked,_⟩ := atBatch pass part ran (by simp [ops]) batch
  have tape := batch.tape
  rw [ops] at checked tape
  obtain ⟨_,_,_,_,installed⟩ := QuantityTape.position tape
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,eligible,_⟩ :=
    QuantityLink.signed pass.original.quantities part ran ops
  obtain ⟨host,subject,stored,idx,frame,fresh,owned,current,persisted⟩ :=
    PurposeHost.registration checked eligible
  exact ⟨entry,policy,is,host,subject,stored,batch,hit,idx,frame,installed,fresh,owned,current,persisted⟩

end SoraSwap.PurposeExecution
