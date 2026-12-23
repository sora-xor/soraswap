/- SPDX-License-Identifier: Apache-2.0 -/
import C10ExportPath
import SoraSwap.ExportProof

/-! Locate the writer in the exported path for every signed monetary step
and every original D7 effect. The effect ordinal skips registrations.
The host index counts every operation, including registrations. -/
namespace ExportWriter
open SoraSwap
open StateRoot (Bytes utf8)
open GrantRecord (Env Tx Result)
open GrantReview (Verified Site)
open GrantPayment (Link)
open GrantWriter (Point)
open ExportFields (Frame Paths)
open ExportPath (Paired Matches)
open KeyedWorld (World)
open QuantityCoverage (Authority)
open QuantitySource (Entry)
open QuantityFact (Fact monetary)
open QuantityTape (count registrations)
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

def Payment (env : Env n) (c : Data pop n) (paths : Paths) (i : Nat) (left : List (Op n))
    (a : State n) (o : Op n) (raw : Fact Bytes) (instr : Instruction) (p : Point n) :=
  ∃ cols fs before frame, paths[i]? = some cols ∧ cols[left.length]? = some fs ∧
    fs = before ++ [frame] ∧ Paired (Matches env) p.parents before ∧
    Matches env p.leaf frame ∧ frame.subject = instr.subject ∧
    raw.grant.authority = QuantityAuthority.digest frame.subject ∧
    raw.grant.context = (PurposeFrames.purpose {instr with subject := frame.subject}).val ∧
    (PurposeIssuer.closes a o = true → c.r.issuer o.asset = frame.subject)

variable {env : Env n} {c : Data pop n} {jobs : List (Tx n)} {w v : Store} {auth : Authority}
  {first last : World} {actual : List Bytes} {i j : Nat} {x : Call n} {l tail : List (Step pop n)}
  {left right : List (Op n)} {o : Op n} {t a b : State n} {is : List (Input n)}
  {h : Input n} {instr : Instruction} {policy : Policy} {y : Entry} {raw : Fact Bytes} {f : Fact Nat}
  {paths : Paths} {tx : Tx n} {s u : Store} {z : Result n} {p : Point n}

theorem payment (pathsOk : ExportPath.check env jobs paths = true)
    (link : Link env c jobs actual policy y i j x left o right a b raw f is h instr tx s u z p) :
    Payment env c paths i left a o raw instr p := by
  obtain ⟨cols,fs,before,frame,atJob,atHost,eq,parents,leaf,account⟩ :=
    ExportPath.site pathsOk link.site
  refine ⟨cols,fs,before,frame,atJob,atHost,eq,parents,leaf,account,?_,?_,?_⟩
  · rw [leaf.subject]; exact link.grant
  · rw [leaf.subject]; exact link.context
  · rw [leaf.subject]; exact link.closing

theorem issuance {subject : Bytes} {frame : Frame}
    (site : Site env c jobs i x left o right h subject tx s u z p)
    (leaf : Matches env p.leaf frame) (supply : AssetTrace.kind o.action ≠ .transfer) :
    frame.permission = some (utf8 "AssetOps") ∧
    NativeC10Grants.Granted (GrantRecord.read env tx left.length p.before).grants p.leaf.caller
      (.instanceGrant p.leaf.address "AssetOps") ∧
    NativeC10Grants.Granted (GrantRecord.read env tx (left.length+1) p.after).grants p.leaf.caller
      (.instanceGrant p.leaf.address "AssetOps") := by
  obtain ⟨rule,prior,current,_⟩ := GrantWriter.issuance site.issued site.native supply
  have permission := leaf.permission
  rw [rule] at permission
  exact ⟨Option.some.inj permission.symm,prior,current⟩

theorem original (pass : Verified env c jobs w v auth first last actual)
    (pathsOk : ExportPath.check env jobs paths = true)
    (atCall : c.e.source[i]? = some y) (atEffect : y.effects[j]? = some raw) :
    ∃ l x tail t policy left o right a b f is h instr tx s u z p,
      c.xs = l ++ .invoke x :: tail ∧ Ledger.run x.inv.auth (ledger c.s l) x.inv.ops = some t ∧
      Batch auth c.pin c.r c.derive c.s l c.allow c.rules c.e i x y policy ∧
      x.inv.ops = left ++ o :: right ∧ monetary o = true ∧ count left = j ∧
      Ledger.run x.inv.auth (ledger c.s l) left = some a ∧ Ledger.step x.inv.auth a o = some b ∧
      Link env c jobs actual policy y i j x left o right a b raw f is h instr tx s u z p ∧
      tx.run.s = ledger c.s l ∧ LifeHistory.Live c env.clock i left.length y raw ∧
      Payment env c paths i left a o raw instr p := by
  obtain ⟨l,x,tail,t,policy,left,o,right,a,b,f,is,h,instr,tx,s,u,z,p,
    part,ran,batch,prior,step,link,opening⟩ := GrantPayment.original pass atCall atEffect
  have money := (QuantityFact.funded step link.payment.effect.original.exact).1
  exact ⟨l,x,tail,t,policy,left,o,right,a,b,f,is,h,instr,tx,s,u,z,p,part,ran,batch,
    link.site.ops,money,link.ordinal,prior,step,link,opening,link.live,payment pathsOk link⟩

theorem signed (pass : Verified env c jobs w v auth first last actual)
    (pathsOk : ExportPath.check env jobs paths = true)
    (part : c.xs = l ++ .invoke x :: tail)
    (ran : Ledger.run x.inv.auth (ledger c.s l) x.inv.ops = some t)
    (ops : x.inv.ops = left ++ o :: right) (money : monetary o = true) :
    let idx := (EffectAudit.batches c.s (SignerAudit.inputs l)).length
    ∃ y policy a b raw f is h instr tx s u z p,
      Batch auth c.pin c.r c.derive c.s l c.allow c.rules c.e idx x y policy ∧
      c.e.source[idx]? = some y ∧ y.effects[count left]? = some raw ∧
      Ledger.run x.inv.auth (ledger c.s l) left = some a ∧ Ledger.step x.inv.auth a o = some b ∧
      Link env c jobs actual policy y idx (count left) x left o right a b raw f is h instr tx s u z p ∧
      tx.run.s = ledger c.s l ∧ LifeHistory.Live c env.clock idx left.length y raw ∧
      Payment env c paths idx left a o raw instr p := by
  obtain ⟨y,policy,a,b,raw,f,is,h,instr,tx,s,u,z,p,batch,prior,step,link,opening⟩ :=
    GrantPayment.signed pass part ran ops money
  exact ⟨y,policy,a,b,raw,f,is,h,instr,tx,s,u,z,p,batch,batch.source,
    link.payment.effect.original.effect,prior,step,link,opening,link.live,payment pathsOk link⟩

theorem registered {asset : Ledger.Asset} (pass : Verified env c jobs w v auth first last actual)
    (pathsOk : ExportPath.check env jobs paths = true)
    (part : c.xs = l ++ .invoke x :: tail)
    (ran : Ledger.run x.inv.auth (ledger c.s l) x.inv.ops = some t)
    (ops : x.inv.ops = left ++ ⟨asset,.registerOnce⟩ :: right) :
    let idx := (EffectAudit.batches c.s (SignerAudit.inputs l)).length
    let id := c.r.keys.definition asset
    ∃ y policy h tx s u z p stored a b cols fs before frame,
      Batch auth c.pin c.r c.derive c.s l c.allow c.rules c.e idx x y policy ∧
      Ledger.run x.inv.auth (ledger c.s l) left = some a ∧
      Ledger.step x.inv.auth a ⟨asset,.registerOnce⟩ = some b ∧ b.policy asset = .once ∧
      Site env c jobs idx x left ⟨asset,.registerOnce⟩ right h (GrantAddress.account p.leaf.address)
        tx s u z p ∧
      GrantLayout.Covered env c asset ∧
      (∃ time, LifeHistory.Birth c env.clock idx left.length (registrations left) y policy id time) ∧
      QuantityLifecycle.Installed c.pin.network policy.authorities.plan y c.e.tokens id
        (registrations left) ∧
      c.e.tables.initial.assets.image id = none ∧ c.e.tables.final.assets.image id = some stored ∧
      paths[idx]? = some cols ∧ cols[left.length]? = some fs ∧ fs = before ++ [frame] ∧
      Paired (Matches env) p.parents before ∧ Matches env p.leaf frame ∧
      frame.subject = GrantAddress.account p.leaf.address ∧ frame.permission = some (utf8 "AssetOps") ∧
      PurposeHost.owner id (c.r.registration asset) = some frame.subject ∧
      PurposeHost.owner id stored = some frame.subject := by
  obtain ⟨y,policy,h,tx,s,u,z,p,stored,batch,site,layout,birth,installed,fresh,closing,holder,owner⟩ :=
    GrantPayment.registered pass part ran ops
  obtain ⟨cols,fs,before,frame,atJob,atHost,eq,parents,leaf,account⟩ := ExportPath.site pathsOk site
  have tape := batch.tape
  rw [ops] at tape
  obtain ⟨a,b,prior,step,_⟩ := QuantityTape.position tape
  have named := (issuance site leaf (by intro eq; contradiction)).1
  refine ⟨y,policy,h,tx,s,u,z,p,stored,a,b,cols,fs,before,frame,batch,prior,step,
    Ledger.registered step,site,layout,birth,installed,fresh,closing,atJob,atHost,eq,parents,leaf,
    account,named,?_,?_⟩
  · rw [account]; exact holder
  · rw [account]; exact owner

end ExportWriter

open Lean in
run_elab do
  for name in #[
      `ExportWriter.payment,
      `ExportWriter.issuance,
      `ExportWriter.original,
      `ExportWriter.signed,
      `ExportWriter.registered] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
