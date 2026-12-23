/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10SeedABI
import SoraSwap.CodeC10SeedLedger
import SoraSwap.CodeC10Targets
import SoraSwap.CodeSeedRelease

/-! Bind the C10 executor's two nested sites to a single supplied pool file
and replay accepted seed requests against the original ledger grants.
The host must route PoolContract to this pool, enforce the child permissions
and provide the clock, state and liquidity terms used by SeedPosted. -/
namespace SoraSwap.CodeC10SeedRelease
open CodeImage (File Root)
open CodeC10TargetRows (Call Bound)
open CodeC10SeedABI (poolDigest)
open CodeSeedGate (selected access authorize Consistent applyOutput)
open CodeC10SeedLedger (step execute history simulate)
open CodeSeedSettlement (Permit)
open CodeSeedCommit (extract lines)
open CodeSeedRuntime (receipt)
open CodeSeedOrigins (Source Protected)
open SeedPosted (Manager Applied Route At State Action Ready History)
open AssetAccess (Entry Role)
open AssetPermit (Approval)
open MultiSigner (Step Row events journal)
open PostedHistory (Policy scan posted batch)
open SignerTimeline (Population Event)
open CanonicalRequest (Accepted signed)
open SharedObserver (Before)

def seed : Call :=
  ⟨⟨677,1,"dlmm.dlmm_pool.seed_launchpad_liquidity"⟩,27,6,28,112,3,5,"seed_launchpad_liquidity",26252⟩

def account : Call :=
  ⟨⟨857,2,"dlmm.dlmm_pool.execution_account"⟩,32,6,29,80,3,1,"execution_account",11924⟩

def record (c : Call) :=
  ([c.site.pc,c.site.flag,c.index,c.argReg,c.inputs,c.frame,c.outputs,c.ordinal,c.address],
    c.site.name,c.method)

theorem faithful (a b : Call) : record a = record b → a = b := by
  rcases a with ⟨⟨_,_,_⟩,_,_,_,_,_,_,_,_⟩
  rcases b with ⟨⟨_,_,_⟩,_,_,_,_,_,_,_,_⟩
  simp [record]
  grind

def roles (entries : List Entry) (name : String) :=
  (entries.filter fun e => e.name == name).map fun e => (e.mutable,e.role)

def check (file : File) (entries : List Entry) (calls : List Call) :=
  CodeC10SeedProgram.check file && CodeC10SeedABI.check file &&
    decide (calls.map record = [seed,account].map record) &&
    (CodeSeedBlocks.actions.all fun m => decide (selected entries m = [access m])) &&
    (SeedPosted.routes.all fun r => decide (roles entries r.name = [(true,.assetOps)])) &&
    decide (roles entries seed.site.name = [(true,.assetOps)] ∧
      roles entries account.site.name = [(false,.anyone)])

structure Verified (file pool : File) (entries : List Entry) (roots : List Root) : Prop where
  program : CodeC10SeedProgram.check file = true
  abi : CodeC10SeedABI.Verified file
  executor : ∀ m, selected entries m = [access m]
  outer : ∀ r : Route, roles entries r.name = [(true,.assetOps)]
  child : roles entries seed.site.name = [(true,.assetOps)] ∧
    roles entries account.site.name = [(false,.anyone)]
  targets : CodeC10Targets.Result [pool] entries file roots [seed,account]
  layout : CodeC10Image.layout pool = true
  owner : pool.owner = "dlmm.dlmm_pool"
  digest : poolDigest file = CodeDigest.hash pool
  deposit : Bound file pool (CodeDigest.hash pool) seed
  subject : Bound file pool (CodeDigest.hash pool) account

variable {file pool : File} {entries : List Entry} {roots : List Root}

theorem verified {calls : List Call} (ok : check file entries calls = true)
    (links : CodeC10Targets.Result [pool] entries file roots calls) :
    Verified file pool entries roots := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨program,abi⟩,rows⟩,executor⟩,outer⟩,child⟩ := ok
  have eq := (List.map_inj_right faithful).mp rows
  subst calls
  obtain ⟨p,h,layout,deposit,_⟩ := links.exact seed (by simp)
  obtain ⟨q,g,_,subject,_⟩ := links.exact account (by simp)
  rw [List.mem_singleton] at h g
  subst p q
  refine ⟨program,CodeC10SeedABI.verified abi,fun m => executor m ?_,fun r => outer r ?_,
    child,links,layout,?_,?_,deposit,subject⟩
  · cases m <;> decide +kernel
  · cases r <;> decide +kernel
  · exact (String.append_left_inj ".").mp
      ((String.append_left_inj seed.method).mp deposit.2.2.2.symm)
  · exact deposit.2.1.2.2.2.2.2.1

variable {n : Nat} {p : Population} {d : Policy n} {c : Manager n}
  {s v start finish : State n} {x : MultiSigner.Call n} {a : Approval n}
  {r : Route} {actor : Fin n} {i : Action} {req : Accepted}
  {xs : List (Step p n)} {before after : List (Row n)} {row : Row n}

theorem permission (image : Verified file pool entries roots)
    (app : Applied d c s x v a r actor i) (member : x.inv.entry ∈ entries) :
    c.assetOps a.ticket = true ∧ x.inv.entry.mutable = true ∧ x.inv.entry.role = .assetOps := by
  have h : (x.inv.entry.mutable,x.inv.entry.role) ∈ roles entries r.name :=
    List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨member,beq_iff_eq.mpr app.entry⟩,rfl⟩
  rw [image.outer,List.mem_singleton,Prod.mk.injEq] at h
  exact ⟨app.granted,h⟩

theorem checkedHistory (image : Verified file pool entries roots) (initial : Ready c start)
    (scanned : scan (step file d c) start (posted start.ledger xs) = some finish) :
    SeedPosted.Checked d c start xs finish := by
  rw [history image.program] at scanned
  exact SeedPosted.verified initial scanned

def replayRequest (file : File) (entries : List Entry)
    (d : Policy n) (c : Manager n) (s : State n) (k : Nat) (req : Accepted)
    (auth : Ledger.Admit n) (permit : Permit n) := do
  let (now,actor,_,i) ← CodeSeedSigned.restore d.users c d.resolve k req.val
  let call ← extract c s actor now i
  guard (authorize entries .seed (permit call.sender))
  execute file c s call.sender now call.base call.quote call.left call.right auth

structure Settled (file : File) (c : Manager n) (s v : State n) (x : MultiSigner.Call n)
    (actor : Fin n) (i : Action) (call : CodeSeedCommit.Call n) (m : Liquidity.Terms) : Prop where
  extracted : extract c s actor v.slot i = some call
  sender : call.sender = c.factory.account
  ordered : lines c call = x.inv.ops
  accepted : Liquidity.Projection.accept (SeedPosted.order c call.base call.quote)
    s.base.reserve s.quote.reserve s.base.total = some m
  minted : SeedPosted.Mint c s v call.base call.quote m
  positive : 0 < call.base ∧ 0 < call.quote ∧ 0 < m.minted
  run : execute file c s call.sender v.slot call.base call.quote call.left call.right x.inv.auth =
    some (receipt c s v.slot call.base call.quote m,v.ledger)
  ledger : v.ledger.supply = s.ledger.supply ∧
    ∀ coin, v.ledger.balance coin c.executor = s.ledger.balance coin c.executor
  updated : ∀ store, Consistent c s store →
    Consistent c v (applyOutput store (receipt c s v.slot call.base call.quote m))

theorem settled (image : Verified file pool entries roots) (app : Applied d c s x v a r actor i)
    (ready : Ready c s) : ∃ call m, Settled file c s v x actor i call m := by
  obtain ⟨next,chosen,after⟩ := app.chosen
  obtain ⟨call,m,w⟩ := CodeSeedCommit.witness chosen
  have mint := w.minted v.ledger
  rw [← after] at mint
  obtain ⟨_,supply,balance,_⟩ := app.preserved ready
  refine ⟨call,m,w.input,w.caller,w.ordered,w.accepted,mint,⟨w.base,w.quote,mint.terms.positive⟩,
    ?_,⟨supply,balance⟩,fun _ prior => (CodeSeedGate.written prior mint).1⟩
  rw [CodeC10SeedLedger.executed image.program app.binding w.accepted,
    ite_eq_left ⟨w.caller,w.base,w.quote⟩]
  have paid := app.actual
  rw [← w.ordered] at paid
  unfold lines at paid
  rw [paid,Option.map_some]

theorem replayed {call : CodeSeedCommit.Call n} {m : Liquidity.Terms}
    (image : Verified file pool entries roots) (paid : Settled file c s v x actor i call m)
    (app : Applied d c s x v a r actor i)
    (read : CodeSeedSigned.restore d.users c d.resolve a.ticket.key req.val =
      some (c.now a.ticket,actor,r,i)) (permit : Permit n) :
    replayRequest file entries d c s a.ticket.key req x.inv.auth permit =
      if permit c.factory.account .assetOps then
        some (receipt c s v.slot call.base call.quote m,v.ledger)
      else none := by
  rw [← app.clock.2] at read
  simp only [replayRequest,read,Option.bind_eq_bind,Option.bind_some,paid.extracted,
    authorize,image.executor,access,paid.run]
  rw [paid.sender]
  cases permit c.factory.account .assetOps <;> rfl

structure Segment (file : File) (d : Policy n) (c : Manager n)
    (start s v finish : State n) (l : List (Step p n)) (x : MultiSigner.Call n)
    (tail : List (Step p n)) : Prop where
  prior : scan (step file d c) start (posted start.ledger l) = some s
  here : step file d c s (batch x) = some v
  later : scan (step file d c) v (posted v.ledger tail) = some finish

theorem atRow (image : Verified file pool entries roots)
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : Ready c start)
    (scanned : scan (step file d c) start (posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ l x tail left right u w t a req s v r actor i j delivery,
      WriterReceipt.Receipt d start.ledger xs before row after l x tail left right u w t a req ∧
      SharedSafety.Secure xs l tail t a.ticket.key req ∧
      Applied d c s x v a r actor i ∧
      At c start s (MultiSigner.ledger start.ledger l) ∧ At c start v t ∧ History c v finish ∧
      CodeSeedSigned.Paid c s v finish actor left row.op right r i ∧
      CodeSeedSigned.decode d.users c d.resolve a.ticket.key req.val.body = some (actor,r,i) ∧
      CodeSeedSigned.restore d.users c d.resolve a.ticket.key req.val =
        some (c.now a.ticket,actor,r,i) ∧
      SharedSafety.Earliest l a.ticket.key req j delivery ∧
      Source (p := p) d c a req actor r i j delivery ∧
      (∀ cut, Before (events xs) cut (.signature a.ticket.key (signed (p.sha a.ticket.key) req.val)) ↔
        ∃ k msg, Event.send k (.browser msg) ∈ (events xs).take cut ∧
          Source (p := p) d c a req actor r i k msg) ∧
      CodeSeedSigned.Position d c start s v finish l x tail left row.op right u w ∧
      Segment file d c start s v finish l x tail ∧
      (x.inv.entry ∈ entries → x.inv.entry.mutable = true ∧ x.inv.entry.role = .assetOps) ∧
      (∃ call m, Settled file c s v x actor i call m ∧
        ∀ permit, replayRequest file entries d c s a.ticket.key req x.inv.auth permit =
          if permit c.factory.account .assetOps then
            some (receipt c s v.slot call.base call.quote m,v.ledger)
          else none) ∧
      ∀ codecs creds idle texts files,
        PrivateCoverage.scan codecs creds (events xs) idle texts files = true →
        Protected xs a.ticket.key j delivery codecs creds texts idle files := by
  rw [history image.program] at scanned
  obtain ⟨l,x,tail,left,right,u,w,t,a,req,s,v,r,actor,i,j,delivery,receipt,secure,app,prior,post,
    later,paid,_,decoded,restored,early,sent,available,position,safe⟩ :=
    CodeSeedOrigins.atRow directory accepted codec initial scanned split
  obtain ⟨call,m,result⟩ := settled image app prior.ready
  have segment : Segment file d c start s v finish l x tail :=
    ⟨by rw [history image.program]; exact position.prior,
     by rw [simulate image.program]; exact position.here,
     by rw [history image.program]; exact position.later⟩
  exact ⟨l,x,tail,left,right,u,w,t,a,req,s,v,r,actor,i,j,delivery,receipt,secure,app,prior,post,later,
    paid,decoded,restored,early,sent,available,position,segment,fun mem => (permission image app mem).2,
    ⟨call,m,result,replayed image result app restored⟩,safe⟩

end SoraSwap.CodeC10SeedRelease
