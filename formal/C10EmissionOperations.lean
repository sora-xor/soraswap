/- SPDX-License-Identifier: Apache-2.0 -/
import C10ExportWriter
import SoraSwap.EmissionSource

/-! Use one native checked transaction for its D7 entry and its paths.
Effects have monetary ordinals. The grant lookup instead uses the full
host position so a registration cannot shift the attributed writer. -/
namespace EmissionOperations
open SoraSwap
open StateRoot (Bytes utf8)
open EmissionInput (Projection Checked Grant supported document column frame)
open EmissionIdentity (grant)
open GrantRecord (Env Tx Result)
open GrantReview (Verified Site)
open GrantPayment (Link)
open GrantWriter (Point)
open ExportFields (Frame)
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

def Issuance (env : Env n) (tx : Tx n) (idx : Nat) (point : Point n) (leaf : Grant) :=
  leaf.authorization = .permission (utf8 "AssetOps") ∧
  NativeC10Grants.Granted (GrantRecord.read env tx idx point.before).grants point.leaf.caller
    (.instanceGrant point.leaf.address "AssetOps") ∧
  NativeC10Grants.Granted (GrantRecord.read env tx (idx+1) point.after).grants point.leaf.caller
    (.instanceGrant point.leaf.address "AssetOps")

def Payment (env : Env n) (c : Data pop n) (row : Checked) (left : List (Op n))
    (a : State n) (o : Op n) (raw : Fact Bytes) (instr : Instruction) (tx : Tx n) (point : Point n) :=
  ∃ before leaf, row.paths[left.length]? = some (before ++ [leaf]) ∧
    Paired (Matches env) point.parents (before.map frame) ∧ Matches env point.leaf (frame leaf) ∧
    leaf.account = instr.subject ∧ raw.grant.authority = QuantityAuthority.digest leaf.account ∧
    raw.grant.context = (PurposeFrames.purpose {instr with subject := leaf.account}).val ∧
    (PurposeIssuer.closes a o = true → c.r.issuer o.asset = leaf.account) ∧
    (AssetTrace.kind o.action ≠ .transfer → Issuance env tx left.length point leaf)

variable {p : Projection} {row : Checked} {env : Env n} {c : Data pop n} {jobs : List (Tx n)}
  {w v : Store} {auth : Authority} {first last : World} {actual : List Bytes} {i j : Nat}
  {x : Call n} {l tail : List (Step pop n)} {left right : List (Op n)} {o : Op n}
  {t a b : State n} {is : List (Input n)} {h : Input n} {instr : Instruction} {policy : Policy}
  {y : Entry} {raw : Fact Bytes} {f : Fact Nat} {tx : Tx n} {s u : Store} {z : Result n}
  {point : Point n}

theorem restore (v : Frame) : frame (grant v) = v := by
  obtain ⟨_,_,_,_,_,_,perm⟩ := v
  cases perm <;> rfl

theorem parents (fs : List Frame) : (fs.map grant).map frame = fs := by
  induction fs with
  | nil => rfl
  | cons v fs ih => rw [List.map_cons,List.map_cons,restore,ih]

theorem selected (source : c.e.source = (document p).entries) :
    c.e.source[i]? = some y ↔ ∃ row, p.checked[i]? = some row ∧ row.call = y := by
  rw [source]
  change (p.checked.map Checked.call)[i]? = some y ↔ _
  rw [List.getElem?_map,Option.map_eq_some_iff]

theorem terminal {cols : List (List Frame)} {fs pre : List Frame} {v : Frame}
    (hp : supported p = true) (hit : p.checked[i]? = some row)
    (atJob : (document p).paths[i]? = some cols) (atHost : cols[j]? = some fs)
    (last : fs = pre ++ [v]) :
    row.paths[j]? = some (pre.map grant ++ [grant v]) := by
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hp).2 row (List.mem_of_getElem? hit)
  change (p.checked.map column)[i]? = some cols at atJob
  rw [List.getElem?_map,hit,Option.map_some] at atJob
  have same : cols.map (List.map grant) = row.paths := by
    rw [← Option.some.inj atJob]
    exact congrArg Checked.paths (EmissionIdentity.transaction row ok)
  rw [← same,List.getElem?_map,atHost,last,Option.map_some,List.map_append]
  rfl

theorem issuance {subject : Bytes} {v : Frame}
    (site : Site env c jobs i x left o right h subject tx s u z point)
    (leaf : Matches env point.leaf v) (supply : AssetTrace.kind o.action ≠ .transfer) :
    Issuance env tx left.length point (grant v) := by
  obtain ⟨permission,prior,current⟩ := ExportWriter.issuance site leaf supply
  exact ⟨by simp [grant,permission],prior,current⟩

theorem native (hp : supported p = true) (hit : p.checked[i]? = some row)
    (link : Link env c jobs actual policy row.call i j x left o right a b raw f is h instr tx s u z point)
    (paid : ExportWriter.Payment env c (document p).paths i left a o raw instr point) :
    Payment env c row left a o raw instr tx point := by
  obtain ⟨cols,fs,pre,v,atJob,atHost,eq,chain,leaf,account,authority,context,close⟩ := paid
  refine ⟨pre.map grant,grant v,terminal hp hit atJob atHost eq,?_,?_,account,authority,context,
    close,issuance link.site leaf⟩
  · rw [parents]; exact chain
  · rw [restore]; exact leaf

theorem payment (hp : supported p = true) (source : c.e.source = (document p).entries)
    (paths : ExportPath.check env jobs (document p).paths = true)
    (link : Link env c jobs actual policy y i j x left o right a b raw f is h instr tx s u z point) :
    ∃ row, p.checked[i]? = some row ∧ row.call = y ∧ row.call.effects[j]? = some raw ∧
      Payment env c row left a o raw instr tx point := by
  obtain ⟨r,hit,rfl⟩ := (selected source).mp link.live.source
  exact ⟨r,hit,rfl,link.payment.effect.original.effect,
    native hp hit link (ExportWriter.payment paths link)⟩

theorem original (hp : supported p = true)
    (pass : Verified env c jobs w v auth first last actual)
    (source : c.e.source = (document p).entries)
    (paths : ExportPath.check env jobs (document p).paths = true)
    (atCall : p.checked[i]? = some row) (atEffect : row.call.effects[j]? = some raw) :
    ∃ l x tail t policy left o right a b f is h instr tx s u z point,
      c.xs = l ++ .invoke x :: tail ∧ Ledger.run x.inv.auth (ledger c.s l) x.inv.ops = some t ∧
      Batch auth c.pin c.r c.derive c.s l c.allow c.rules c.e i x row.call policy ∧
      x.inv.ops = left ++ o :: right ∧ monetary o = true ∧ count left = j ∧
      Ledger.run x.inv.auth (ledger c.s l) left = some a ∧ Ledger.step x.inv.auth a o = some b ∧
      Link env c jobs actual policy row.call i j x left o right a b raw f is h instr tx s u z point ∧
      tx.run.s = ledger c.s l ∧ LifeHistory.Live c env.clock i left.length row.call raw ∧
      Payment env c row left a o raw instr tx point := by
  have entry : c.e.source[i]? = some row.call := (selected source).mpr ⟨row,atCall,rfl⟩
  obtain ⟨l,x,tail,t,policy,left,o,right,a,b,f,is,h,instr,tx,s,u,z,point,
    part,ran,batch,ops,money,ordinal,prior,step,link,opening,live,paid⟩ :=
    ExportWriter.original pass paths entry atEffect
  exact ⟨l,x,tail,t,policy,left,o,right,a,b,f,is,h,instr,tx,s,u,z,point,part,ran,batch,ops,
    money,ordinal,prior,step,link,opening,live,native hp atCall link paid⟩

theorem signed (hp : supported p = true)
    (pass : Verified env c jobs w v auth first last actual)
    (source : c.e.source = (document p).entries)
    (paths : ExportPath.check env jobs (document p).paths = true)
    (part : c.xs = l ++ .invoke x :: tail)
    (ran : Ledger.run x.inv.auth (ledger c.s l) x.inv.ops = some t)
    (ops : x.inv.ops = left ++ o :: right) (money : monetary o = true) :
    let idx := (EffectAudit.batches c.s (SignerAudit.inputs l)).length
    ∃ row policy a b raw f is h instr tx s u z point,
      p.checked[idx]? = some row ∧ row.call.effects[count left]? = some raw ∧
      Batch auth c.pin c.r c.derive c.s l c.allow c.rules c.e idx x row.call policy ∧
      Ledger.run x.inv.auth (ledger c.s l) left = some a ∧ Ledger.step x.inv.auth a o = some b ∧
      Link env c jobs actual policy row.call idx (count left) x left o right a b raw f is h instr tx s u z point ∧
      tx.run.s = ledger c.s l ∧ LifeHistory.Live c env.clock idx left.length row.call raw ∧
      Payment env c row left a o raw instr tx point := by
  obtain ⟨y,policy,a,b,raw,f,is,h,instr,tx,s,u,z,point,batch,atCall,atEffect,prior,step,link,
    opening,live,paid⟩ := ExportWriter.signed pass paths part ran ops money
  obtain ⟨r,hit,rfl⟩ := (selected source).mp atCall
  exact ⟨r,policy,a,b,raw,f,is,h,instr,tx,s,u,z,point,hit,atEffect,batch,prior,step,link,opening,
    live,native hp hit link paid⟩

theorem registered {asset : Ledger.Asset} (hp : supported p = true)
    (pass : Verified env c jobs w v auth first last actual)
    (source : c.e.source = (document p).entries)
    (paths : ExportPath.check env jobs (document p).paths = true)
    (part : c.xs = l ++ .invoke x :: tail)
    (ran : Ledger.run x.inv.auth (ledger c.s l) x.inv.ops = some t)
    (ops : x.inv.ops = left ++ ⟨asset,.registerOnce⟩ :: right) :
    let idx := (EffectAudit.batches c.s (SignerAudit.inputs l)).length
    let id := c.r.keys.definition asset
    ∃ row policy h tx s u z point stored a b before leaf,
      p.checked[idx]? = some row ∧
      Batch auth c.pin c.r c.derive c.s l c.allow c.rules c.e idx x row.call policy ∧
      Ledger.run x.inv.auth (ledger c.s l) left = some a ∧
      Ledger.step x.inv.auth a ⟨asset,.registerOnce⟩ = some b ∧ b.policy asset = .once ∧
      Site env c jobs idx x left ⟨asset,.registerOnce⟩ right h (GrantAddress.account point.leaf.address)
        tx s u z point ∧
      GrantLayout.Covered env c asset ∧
      (∃ time, LifeHistory.Birth c env.clock idx left.length (registrations left) row.call policy id time) ∧
      QuantityLifecycle.Installed c.pin.network policy.authorities.plan row.call c.e.tokens id
        (registrations left) ∧
      c.e.tables.initial.assets.image id = none ∧ c.e.tables.final.assets.image id = some stored ∧
      row.paths[left.length]? = some (before ++ [leaf]) ∧
      Paired (Matches env) point.parents (before.map frame) ∧ Matches env point.leaf (frame leaf) ∧
      leaf.account = GrantAddress.account point.leaf.address ∧ Issuance env tx left.length point leaf ∧
      PurposeHost.owner id (c.r.registration asset) = some leaf.account ∧
      PurposeHost.owner id stored = some leaf.account := by
  obtain ⟨y,policy,h,tx,s,u,z,point,stored,a,b,cols,fs,pre,writer,batch,prior,step,once,site,
    layout,birth,installed,fresh,closing,atJob,atHost,eq,chain,leaf,account,_,holder,owner⟩ :=
    ExportWriter.registered pass paths part ran ops
  obtain ⟨r,hit,rfl⟩ := (selected source).mp batch.source
  have named := issuance site leaf (by intro wrong; contradiction)
  refine ⟨r,policy,h,tx,s,u,z,point,stored,a,b,pre.map grant,grant writer,hit,batch,prior,step,once,
    site,layout,birth,installed,fresh,closing,terminal hp hit atJob atHost eq,?_,?_,account,named,
    holder,owner⟩
  · rw [parents]; exact chain
  · rw [restore]; exact leaf

end EmissionOperations

open Lean in
run_elab do
  for name in #[
      `EmissionOperations.restore,
      `EmissionOperations.parents,
      `EmissionOperations.selected,
      `EmissionOperations.terminal,
      `EmissionOperations.issuance,
      `EmissionOperations.native,
      `EmissionOperations.payment,
      `EmissionOperations.original,
      `EmissionOperations.signed,
      `EmissionOperations.registered] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
