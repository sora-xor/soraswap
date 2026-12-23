/- SPDX-License-Identifier: Apache-2.0 -/
import C10GrantReview

/-! Relate each payment and each registration to the deployed program
at the exact execution position. An identical amount later in the same
call cannot replace this operation. -/
namespace GrantPayment
open SoraSwap
open GrantRecord (Env Tx Result)
open GrantReview (Verified Site table)
open GrantWriter (Point)
open GrantBook (bind)
open StateRoot (Bytes)
open KeyedWorld (World)
open QuantityCoverage (Authority)
open QuantitySource (Entry)
open QuantityFact (Fact monetary)
open QuantityTape (count)
open PurposePlan (Policy)
open PurposeContract (Data)
open PurposeCoverage (Batch)
open PurposeFrames (Instruction)
open SignerTimeline (Population)
open Ledger (Op State)
open NativeProgram (Store)
open MultiSigner (Call Step ledger)
open CodeC10HostQueue (Input)

variable {n : Nat} {pop : Population}

structure Link (env : Env n) (c : Data pop n) (jobs : List (Tx n))
    (actual : List Bytes) (policy : Policy) (y : Entry) (i j : Nat) (x : Call n)
    (left : List (Op n)) (o : Op n) (right : List (Op n)) (a b : State n)
    (raw : Fact Bytes) (f : Fact Nat) (is : List (Input n)) (h : Input n) (instr : Instruction)
    (tx : Tx n) (s t : Store) (z : Result n) (p : Point n) : Prop where
  ordinal : count left = j
  payment : PurposeExecution.Payment (bind c (table jobs)) policy y actual i left.length j
    a b o raw f is h instr
  site : Site env c jobs i x left o right h instr.subject tx s t z p
  grant : raw.grant.authority = QuantityAuthority.digest (GrantAddress.account p.leaf.address)
  context : raw.grant.context = (PurposeFrames.purpose
    {instr with subject := GrantAddress.account p.leaf.address}).val
  closing : PurposeIssuer.closes a o = true → c.r.issuer o.asset = GrantAddress.account p.leaf.address
  live : LifeHistory.Live c env.clock i left.length y raw
  definition : GrantLayout.Covered env c o.asset
  keys : ∀ k ∈ GrantWallet.touched o, ∃ id, GrantLayout.Bound env c.r.keys c.d o.asset k id

variable {env : Env n} {c : Data pop n} {jobs : List (Tx n)} {w v : Store} {auth : Authority}
  {first last : World} {actual : List Bytes} {i j : Nat} {x : Call n} {l tail : List (Step pop n)}
  {left right : List (Op n)} {o : Op n} {t a b : State n} {is : List (Input n)}
  {h : Input n} {instr : Instruction} {policy : Policy} {y : Entry} {raw : Fact Bytes} {f : Fact Nat}

theorem join (pass : Verified env c jobs w v auth first last actual)
    (part : c.xs = l ++ .invoke x :: tail)
    (ran : Ledger.run x.inv.auth (ledger c.s l) x.inv.ops = some t)
    (batch : Batch auth c.pin c.r c.derive c.s l c.allow c.rules c.e i x y policy)
    (ops : x.inv.ops = left ++ o :: right) (index : count left = j)
    (paid : PurposeExecution.Payment (bind c (table jobs)) policy y actual i left.length j
      a b o raw f is h instr) :
    ∃ tx s u z p, Link env c jobs actual policy y i j x left o right a b raw f is h instr tx s u z p ∧
      tx.run.s = ledger c.s l := by
  obtain ⟨hit,prefixEq⟩ := GrantReview.selected part ran ops batch.index
  obtain ⟨tx,s,u,z,p,site⟩ := GrantReview.executed pass hit ops paid.inputs paid.location paid.source
  have opening := site.opening
  rw [prefixEq,QuantityChain.state] at opening
  refine ⟨tx,s,u,z,p,⟨index,paid,site,?_,?_,?_,?_,?_,?_⟩,opening⟩
  · rw [site.bytes,paid.authority]
  · rw [site.bytes]
    exact paid.context
  · intro close
    rw [site.bytes]
    exact (paid.issuance close).symm
  · exact LifeHistory.payment pass.lifecycle hit batch.source ops index paid.effect.original
  · exact GrantLayout.atAsset pass.layout hit (by rw [ops]; simp)
  · intro k mem
    exact GrantLayout.atOp pass.layout hit (by rw [ops]; simp) mem

theorem original (pass : Verified env c jobs w v auth first last actual)
    (atCall : c.e.source[i]? = some y) (atEffect : y.effects[j]? = some raw) :
    ∃ l x tail t policy left o right a b f is h instr tx s u z p,
      c.xs = l ++ .invoke x :: tail ∧ Ledger.run x.inv.auth (ledger c.s l) x.inv.ops = some t ∧
      Batch auth c.pin c.r c.derive c.s l c.allow c.rules c.e i x y policy ∧
      Ledger.run x.inv.auth (ledger c.s l) left = some a ∧ Ledger.step x.inv.auth a o = some b ∧
      Link env c jobs actual policy y i j x left o right a b raw f is h instr tx s u z p ∧
      tx.run.s = ledger c.s l := by
  obtain ⟨l,x,tail,t,policy,left,o,right,a,b,f,is,h,instr,part,ran,batch,ops,_,idx,prior,step,paid⟩ :=
    PurposeExecution.original pass.checked.accepted atCall atEffect
  obtain ⟨tx,s,u,z,p,link,opening⟩ := join pass part ran batch ops idx paid
  exact ⟨l,x,tail,t,policy,left,o,right,a,b,f,is,h,instr,tx,s,u,z,p,part,ran,batch,prior,step,link,opening⟩

theorem signed (pass : Verified env c jobs w v auth first last actual)
    (part : c.xs = l ++ .invoke x :: tail)
    (ran : Ledger.run x.inv.auth (ledger c.s l) x.inv.ops = some t)
    (ops : x.inv.ops = left ++ o :: right) (money : monetary o = true) :
    let idx := (EffectAudit.batches c.s (SignerAudit.inputs l)).length
    ∃ y policy a b raw f is h instr tx s u z p,
      Batch auth c.pin c.r c.derive c.s l c.allow c.rules c.e idx x y policy ∧
      Ledger.run x.inv.auth (ledger c.s l) left = some a ∧ Ledger.step x.inv.auth a o = some b ∧
      Link env c jobs actual policy y idx (count left) x left o right a b raw f is h instr tx s u z p ∧
      tx.run.s = ledger c.s l := by
  obtain ⟨y,policy,a,b,raw,f,is,h,instr,batch,prior,step,paid⟩ :=
    PurposeExecution.signed pass.checked.accepted part ran ops money
  obtain ⟨tx,s,u,z,p,link,opening⟩ := join pass part ran batch ops rfl paid
  exact ⟨y,policy,a,b,raw,f,is,h,instr,tx,s,u,z,p,batch,prior,step,link,opening⟩

theorem registered {asset : Ledger.Asset} (pass : Verified env c jobs w v auth first last actual)
    (part : c.xs = l ++ .invoke x :: tail)
    (ran : Ledger.run x.inv.auth (ledger c.s l) x.inv.ops = some t)
    (ops : x.inv.ops = left ++ ⟨asset,.registerOnce⟩ :: right) :
    let idx := (EffectAudit.batches c.s (SignerAudit.inputs l)).length
    let id := c.r.keys.definition asset
    ∃ y policy h tx s u z p stored,
      Batch auth c.pin c.r c.derive c.s l c.allow c.rules c.e idx x y policy ∧
      Site env c jobs idx x left ⟨asset,.registerOnce⟩ right h (GrantAddress.account p.leaf.address)
        tx s u z p ∧
      GrantLayout.Covered env c asset ∧
      (∃ time, LifeHistory.Birth c env.clock idx left.length (QuantityTape.registrations left)
        y policy id time) ∧
      QuantityLifecycle.Installed c.pin.network policy.authorities.plan y c.e.tokens id
        (QuantityTape.registrations left) ∧
      c.e.tables.initial.assets.image id = none ∧ c.e.tables.final.assets.image id = some stored ∧
      PurposeHost.owner id (c.r.registration asset) = some (GrantAddress.account p.leaf.address) ∧
      PurposeHost.owner id stored = some (GrantAddress.account p.leaf.address) := by
  obtain ⟨y,policy,is,h,subject,stored,batch,hit,atHost,source,installed,fresh,owner,closing,final⟩ :=
    PurposeExecution.registered pass.checked.accepted part ran ops
  have selected := (GrantReview.selected part ran ops batch.index).1
  obtain ⟨tx,s,u,z,p,site⟩ := GrantReview.executed pass selected ops hit atHost source
  have eq := site.bytes
  subst subject
  have pinned := GrantLayout.atAsset (o := ⟨asset,.registerOnce⟩) pass.layout selected
    (by rw [ops]; simp)
  obtain ⟨k,req,tag,_,approved,_⟩ := batch.approved
  have policyAt : PurposePlan.lookup c.rules x = some policy := by
    rw [PurposePlan.lookup,tag]
    exact approved
  have birth := LifeHistory.registration pass.lifecycle selected batch.source ops rfl policyAt
  exact ⟨y,policy,h,tx,s,u,z,p,stored,batch,site,pinned,birth,installed,fresh,closing,owner,final⟩

end GrantPayment

open Lean in
run_elab do
  for name in #[
      `GrantPayment.join,
      `GrantPayment.original,
      `GrantPayment.signed,
      `GrantPayment.registered] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
