/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10RoutedSwap
import SoraSwap.CodeC10DlmmSequence
import SoraSwap.FillRoute

/-!
Interpret an approved swap in the checked pool and router programs.
The opening host fields are a projection of the approved venue. The
pool address, isolated allocation, scratch bytes and call depth are
parameters. Compare the decoded operations, ledger and *physical*
inventory and cursor with the signed payment history.
-/
namespace SoraSwap.CodeC10DlmmReplay
open CodeC10Policy (Loaded)
open CodeC10Pool (Checked)
open CodeC10PoolSwap (prepare updated cursor)
open CodeC10Dispatch (Table rows)
open CodeC10RouteLink (Target)
open CodeC10RoutedSwap (answer)
open CodeRouteBinding (method)
open CodeRoutePrograms (code)
open CodeQuoteEval (Inputs)
open SwapIntent (Venue Route Quote instructions)
open SwapHistory (turn)
open SwapFees (Inventory)
open BinCache (orient)
open FillHeap (Heap Allocated)
open FillReader (Reg)
open AssetIntent (Ticket)
open MultiSigner (Directory)
open AssetInstruction (Resolution)
open Ledger (State Admit Op)

structure Context where
  address : Nat
  base : Nat
  region : Allocated base
  heap : Heap
  regs : Reg
  scratch : Nat → Nat → Nat
  depth : Nat

variable {n : Nat} {v : Venue n} {r : Route} {q : Quote n} {i : Fin n}
  {router pool : Loaded} {users : Directory} {ρ : Resolution n} {t : Ticket}
  {auth : Admit n} {s z : State n} {stock : Inventory}
  {files : List Loaded} {table : Table}

def inner (v : Venue n) (i : Fin n) (c : Context) : Inputs :=
  ⟨fun field => match field with
    | 0 => i.val | 15 => v.vault.val | 58 => v.asset true | 60 => v.asset false | _ => 0,
    fun _ => true,fun _ => none,c.scratch⟩

def outer (v : Venue n) (i : Fin n) (c : Context) : Inputs :=
  ⟨fun field => match field with
    | 0 => i.val | 14 => v.asset true | 15 => v.asset false | 16 => v.router.val
    | 18 => c.address | _ => 0,
    fun _ => true,
    fun _ => some ((if v.base then v.pool.cfg.baseScale else v.pool.cfg.quoteScale).getD 28).val,
    c.scratch⟩

theorem snapshot (c : Context) (v : Venue n) (i : Fin n) :
    CodeRoutePool.Snapshot v (outer v i c) i c.address ∧ CodeRoutePool.Ready v (outer v i c) :=
  ⟨⟨rfl,rfl,fun b => by cases b <;> rfl,rfl⟩,rfl,rfl,rfl⟩

/-- Decode the ordered proposal separately from commitment, so equality
    with the journal cannot be witnessed by a fallback to opening state. -/
def proposal (router pool : Loaded) (v : Venue n) (r : Route) (q : Quote n)
    (stock : Inventory) (c : Context) : Option (List (Op n)) :=
  if r.via then
    let a := answer pool.file (inner v v.router c) v c.address c.base c.heap c.regs stock
    CodeC10RoutePool.propose v c.address (CodeC10RouteEval.stage router.file (outer v q.trader c)
      a c.depth (method r) q.amount (code v.base) q.minimum)
  else
    (prepare pool.file (inner v q.trader c) v c.base q.amount q.minimum r.full
      c.heap c.regs stock).map fun result => result.1.ops

def post (router pool : Loaded) (v : Venue n) (r : Route) (q : Quote n)
    (stock : Inventory) (c : Context) (auth : Admit n) (s : State n) :=
  if r.via then
    CodeC10RoutedSwap.commit router.file pool.file (outer v q.trader c) (inner v v.router c)
      v c.address c.base c.heap c.regs stock c.depth (method r) q.amount (code v.base)
      q.minimum auth s
  else
    CodeC10PoolSwap.commit pool.file (inner v q.trader c) v c.base q.amount q.minimum r.full
      c.heap c.regs stock auth s

theorem computed (routes : CodeC10RouteTable.Verified router.file) (ok : Checked pool)
    (price : SwapIntent.price v r users ρ t = some q)
    (valid : BinIndex.Valid v.pool.ids v.pool.active v.pool.step)
    (linked : SwapFees.Linked v.pool stock)
    (sent : Ledger.run auth s (instructions v r q) = some z) (c : Context) :
    proposal router pool v r q stock c = some (instructions v r q) ∧
    post router pool v r q stock c auth s =
      (z,cursor v.pool q.amount,updated v.pool q.amount stock) := by
  have priced := SwapIntent.priced price
  have ran := priced.executed
  by_cases via : r.via = true
  · obtain ⟨write,full,_⟩ := CodeRouteBinding.routed via
    have side := (CodeRouteBinding.words via price).2
    have snap : CodePoolExecution.Snapshot v (inner v v.router c) v.router :=
      ⟨rfl,rfl,rfl,rfl,(priced.middle via).2,valid⟩
    obtain ⟨fields,ready⟩ := snapshot c v q.trader
    rw [full] at ran
    obtain ⟨pass,used,_⟩ := CodeRoutePool.accepted fields ready ran
    rw [instructions,ite_eq_left via,used] at sent
    constructor
    · rw [proposal,ite_eq_left via,CodeC10RoutePool.proposed routes fields ready
        (CodeC10RoutedSwap.reply ok snap c.region linked _ _ _ _ _ _) side,ran,Option.map_some,
        ite_eq_right write,instructions,ite_eq_left via,used]
    · rw [post,ite_eq_left via,CodeC10RoutedSwap.commitExact routes ok fields snap
        c.region linked write side,ite_eq_left pass,ran,Option.bind_some,sent]
      rfl
  · have snap : CodePoolExecution.Snapshot v (inner v q.trader c) q.trader :=
      ⟨rfl,rfl,rfl,rfl,priced.outside,valid⟩
    have ops : instructions v r q =
        CodeC10PoolSwap.transfers v q.trader q.used q.paid := by
      rw [instructions,ite_eq_right via]
      rfl
    rw [ops] at sent
    constructor
    · rw [proposal,ite_eq_right via,CodeC10PoolSwap.prepared ok snap c.region linked,ran,ops]
      rfl
    · rw [post,ite_eq_right via,CodeC10PoolSwap.commitExact ok snap c.region linked,ran,
        Option.bind_some,sent]
      rfl

/-- Replay the same priced request under another admission policy.
    Rejection at any transfer, even the last routed leg, discards all
    prior balance changes and the pending inventory and cursor. -/
theorem refused (routes : CodeC10RouteTable.Verified router.file) (ok : Checked pool)
    (price : SwapIntent.price v r users ρ t = some q)
    (valid : BinIndex.Valid v.pool.ids v.pool.active v.pool.step)
    (linked : SwapFees.Linked v.pool stock)
    (failed : Ledger.run auth s (instructions v r q) = none) (c : Context) :
    post router pool v r q stock c auth s = (s,v.pool.active,stock) := by
  have priced := SwapIntent.priced price
  have ran := priced.executed
  by_cases via : r.via = true
  · obtain ⟨write,full,_⟩ := CodeRouteBinding.routed via
    have side := (CodeRouteBinding.words via price).2
    have snap : CodePoolExecution.Snapshot v (inner v v.router c) v.router :=
      ⟨rfl,rfl,rfl,rfl,(priced.middle via).2,valid⟩
    obtain ⟨fields,ready⟩ := snapshot c v q.trader
    rw [full] at ran
    have used := (CodeRoutePool.accepted fields ready ran).2.1
    rw [instructions,ite_eq_left via,used] at failed
    rw [post,ite_eq_left via]
    apply CodeC10RoutedSwap.rollback routes ok fields snap c.region linked write side
    exact Or.inr (by rw [ran,Option.bind_some,failed])
  · have snap : CodePoolExecution.Snapshot v (inner v q.trader c) q.trader :=
      ⟨rfl,rfl,rfl,rfl,priced.outside,valid⟩
    rw [instructions,ite_eq_right via] at failed
    rw [post,ite_eq_right via,CodeC10PoolSwap.commitExact ok snap c.region linked,ran,
      Option.bind_some,CodeC10PoolSwap.transfers,failed]
    rfl

def destination (files : List Loaded) (table : Table) (router pool : Loaded) (side : Bool) :=
  ∃ cs, ((router.file,router.directory),cs) ∈ (rows files).zip table ∧
    ∃ call ∈ cs, Target call false side ∧
      ∃ root, CodeC10Chain.Destination router call pool root ∧
        root.method = CodeC10RouteLink.method false side

/-- Use the image actually selected in the compiled dispatch table. The
    matching directed pool also serves direct swaps. -/
structure Programs (files : List Loaded) (table : Table) : Prop where
  present : ∃ router ∈ files, router.file.owner = CodeC10RouteTable.owner
  binding : CodeC10RoutedSwap.Bound files table

theorem programs (binding : CodeC10RoutedSwap.Bound files table)
    (present : files.any (fun f => f.file.owner == CodeC10RouteTable.owner) = true) :
    Programs files table :=
  ⟨by simpa only [List.any_eq_true,beq_iff_eq] using present,binding⟩

open LiquidityPosted (Manager)
open PostedHistory (Policy)
open MultiSigner (Call)
open DlmmReturn (Notice)

variable {manager : Manager n} {a l : LiquidityPosted.State n} {d : Policy n}
    {x : Call n} {row : Notice n}

/-- A swap result includes the signed amount and minimum, exact ordered
    operations and all physical bin inventories at the next boundary. -/
def Replayed (files : List Loaded) (table : Table) (manager : Manager n) (d : Policy n)
    (a l : LiquidityPosted.State n) (x : Call n) (row : Notice n) :=
  ∀ side amount minimum full, row.terms = .swap side amount minimum full →
    let v := manager.pool.snapshot row.ticket
    ∃ (path : Route) (q : Quote n), path.name = x.inv.entry.name ∧ path.full = full ∧ v.base = side ∧
      SwapPosted.Fixed (LiquidityPosted.pool manager a) path row.ticket ∧
      SwapIntent.price v path d.users d.resolve row.ticket = some q ∧
      q.trader = row.actor ∧ q.amount = amount ∧ q.minimum = minimum ∧ q.paid = row.result ∧
      SwapIntent.Settlement v path q a.ledger l.ledger ∧
      ∃ router ∈ files, router.file.owner = CodeC10RouteTable.owner ∧
      ∃ pool ∈ files, Checked pool ∧ destination files table router pool side ∧
      ∀ c : Context, let start := turn side a.now.inventory
        proposal router pool v path q start c = some x.inv.ops ∧
        let out := post router pool v path q start c a.market.auth a.ledger
        out.1 = l.ledger ∧ orient side out.2.1 = l.now.cache.active ∧
          turn side out.2.2 = l.now.inventory ∧
        ∀ auth, Ledger.run auth a.ledger x.inv.ops = none →
          post router pool v path q start c auth a.ledger = (a.ledger,v.pool.active,start)

theorem replayed (images : Programs files table) (paid : DlmmPayment.Paid d manager a l x row) :
    Replayed files table manager d a l x row := by
  intro side amount minimum full shape
  cases paid.basis with
  | @edit _ _ _ _ _ kind _ _ _ _ => cases kind <;> contradiction
  | @swap u approval path quote _ fixed offer =>
    cases shape
    let v := manager.pool.snapshot approval.ticket
    have fresh : SwapContinuity.Fresh a.market a.now v := offer.fresh
    have valid := fresh.valid (LiquidityHistory.preserved paid.prior.2).sound.toSound
    have book := CodeC10DlmmFills.linked paid.prior fresh
    have pricing : SwapIntent.price v path d.users d.resolve approval.ticket = some quote :=
      offer.quote
    have ops : instructions v path quote = x.inv.ops := offer.ordered
    have sent : Ledger.run a.market.auth a.ledger (instructions v path quote) = some u.ledger := by
      rw [ops]
      exact paid.executed
    obtain ⟨router,mem,name⟩ := images.present
    obtain ⟨conn,target⟩ := images.binding router mem name
    obtain ⟨cs,row,call,hit,site,pool,inside,root,dest,method,ok,_⟩ := target false v.base
    refine ⟨path,quote,offer.name.symm,rfl,rfl,fixed,pricing,rfl,rfl,rfl,rfl,offer.settled,
      router,mem,name,pool,inside,ok,⟨cs,row,call,hit,site,root,dest,method⟩,?_⟩
    intro c
    obtain ⟨proposed,settled⟩ := computed conn.code ok pricing valid book sent c
    have active : u.cache.active = BinCache.lastTraded v.pool quote.amount :=
      congrArg (fun next => next.cache.active) offer.update
    have inventory : u.inventory = SwapHistory.updated v.pool quote.amount a.now.inventory :=
      congrArg SwapHistory.State.inventory offer.update
    refine ⟨proposed.trans (congrArg some ops),?_,?_,?_,?_⟩
    · rw [settled]; rfl
    · rw [settled]
      exact (FillRoute.cursor _ _ _).trans active.symm
    · rw [settled]
      exact inventory.symm
    · intro auth failed
      exact refused conn.code ok pricing valid book (by rw [ops]; exact failed) c

open CodeC10DlmmSequence (Entry Audited Bundle)
open CodeC10DlmmLayout (Names)
open CodeC10DlmmWitness (Frame)
open StatePoint (Store)
open StateCell (Codec)
open DlmmVerify (Observation)

/-- Preserve all indices and both authenticated openings when recovering
    the corresponding program executions from a mixed history. -/
def Histories (files : List Loaded) (table : Table) :=
  ∀ {n} {names : Names} {manager : Manager n} {start stop : LiquidityPosted.State n}
    {db : Store} {frames : List Frame} {bundles : List Bundle} {codecs : List Codec}
    {seen : List (Observation n)} {rows : List (Notice n)},
    Audited names manager start stop db frames bundles codecs seen rows →
    ∀ (index : Nat) row, rows[index]? = some row →
      ∃ a l w f b k o x, (db :: frames.map Prod.fst)[index]? = some w ∧ frames[index]? = some f ∧
        bundles[index]? = some b ∧ codecs[index]? = some k ∧ seen[index]? = some o ∧
        Entry names manager a l w f b k o x row ∧
        Replayed files table manager o.policy a l x row

theorem histories (images : Programs files table) : Histories files table := by
  intro n names manager start stop db frames bundles codecs seen rows checked i row hit
  obtain ⟨a,l,w,f,b,k,o,x,first,last,proofs,codec,read,entry⟩ := checked.indexed i row hit
  exact ⟨a,l,w,f,b,k,o,x,first,last,proofs,codec,read,entry,replayed images entry.paid⟩

end SoraSwap.CodeC10DlmmReplay
