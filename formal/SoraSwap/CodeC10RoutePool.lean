/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10RouteLink
import SoraSwap.CodeRouteBinding

/-!
Relate the C10 router receipt to the directed, full-fill DLMM model.
A reply hypothesis concerns only the decoded request under consideration.
The venue, caller and asset mapping come from a common snapshot. The
inner transfers are modeled pool effects. Neither execution of the pool
image nor persistence of the router's history call is assumed proved here.
-/
namespace SoraSwap.CodeC10RoutePool
open CodeC10RouteEval (stage expected response pc descriptor)
open CodeC10RouteTable (Verified)
open CodeC10Image (File)
open CodeRouteTable (Method)
open CodeRoutePool (Snapshot Ready)
open CodeRoutePrograms (side code request)
open CodeRouteEval (Allowed Action Answer Receipt)
open CodeQuoteEval (Inputs)
open SwapIntent (Venue Route Quote Settlement)
open CodeRouteBinding (method)
open Ledger (Admit Op State)

variable {n : Nat} {v : Venue n} {e : Inputs} {i : Fin n} {address : Nat}
  {a : Answer} {f : File} {m : Method} {x : Int} {d q limit paid : Nat} {r : Receipt}

/-- The host may respond arbitrarily at other call sites, on other
    arguments or at other pool addresses. -/
def Reply (v : Venue n) (address : Nat) (a : Answer) (direct : Bool) (q limit : Nat) :=
  a (pc direct v.base) (descriptor direct v.base) address (request direct v.base q limit) =
    (SwapExecution.execute v.pool q limit true).map Prod.snd

def model (v : Venue n) (address : Nat) : Answer := fun site desc receiver args =>
  if receiver = address then
    match site,desc,args with
    | 1198,39,[amount,b,minimum,1] =>
      if b = code v.base then (SwapExecution.execute v.pool amount minimum true).map Prod.snd
      else none
    | 1539,41,[amount,minimum] =>
      if v.base then (SwapExecution.execute v.pool amount minimum true).map Prod.snd else none
    | 1642,43,[amount,minimum] =>
      if v.base then none else (SwapExecution.execute v.pool amount minimum true).map Prod.snd
    | _,_,_ => none
  else none

theorem model_reply (v : Venue n) (address : Nat) (direct : Bool) (q limit : Nat) :
    Reply v address (model v address) direct q limit := by
  cases direct <;> cases h : v.base <;>
    simp [Reply,model,pc,descriptor,request,CodeC10RouteTable.swap,h]

/-- Keep the router checks explicit. A successful receipt below does not
    need an independent assumption of pause state or input precision. -/
theorem guarded (ok : Verified f) (pool : e.field 18 = address)
    (reply : Reply v address a (decide (m = .direct)) q limit)
    (direction : side m x = code v.base) :
    stage f e a d m q x limit =
      if Allowed e q (code v.base) then
        (SwapExecution.execute v.pool q limit true).map fun pair =>
          expected e (decide (m = .direct)) v.base q limit pair.2
      else none := by
  have b : decide (code v.base = 1) = v.base := by cases v.base <;> rfl
  rw [CodeC10RouteEval.refinement ok,direction,CodeC10RouteEval.spec,b]
  unfold response
  unfold Reply at reply
  simp only [pool,reply,Option.map_map,Function.comp_def]

theorem evaluated (ok : Verified f) (snap : Snapshot v e i address) (ready : Ready v e)
    (reply : Reply v address a (decide (m = .direct)) q limit)
    (direction : side m x = code v.base) :
    stage f e a d m q x limit =
      (SwapExecution.execute v.pool q limit true).map fun result =>
        expected e (decide (m = .direct)) v.base q limit result.2 := by
  rw [guarded ok snap.pool reply direction]
  cases h : SwapExecution.execute v.pool q limit true with
  | none => simp
  | some pair =>
    obtain ⟨used,p⟩ := pair
    rw [ite_eq_left (CodeRoutePool.accepted snap ready h).1]

/-- A quote and its swap agree on the same venue snapshot, including
    rejection. Each request needs its own matching reply. -/
theorem agreement (ok : Verified f) (pool : e.field 18 = address)
    (quote : Reply v address a true q limit) (swap : Reply v address a false q limit)
    (write : m ≠ .direct) (direction : side m x = code v.base)
    (direct : side .direct x = code v.base) :
    (stage f e a d .direct q x limit).map Receipt.result =
      (stage f e a d m q x limit).map Receipt.result := by
  rw [guarded ok pool quote direct,guarded ok pool (by rwa [decide_eq_false write]) direction]
  split
  · cases SwapExecution.execute v.pool q limit true <;> cases m <;> rfl
  · rfl

theorem completed (ok : Verified f) (pool : e.field 18 = address)
    (reply : Reply v address a (decide (m = .direct)) q limit)
    (direction : side m x = code v.base) (done : stage f e a d m q x limit = some r) :
    Allowed e q (code v.base) ∧
    SwapExecution.execute v.pool q limit true = some (q,r.result) ∧
    0 < r.result ∧ limit ≤ r.result ∧
    r = expected e (decide (m = .direct)) v.base q limit r.result := by
  rw [guarded ok pool reply direction] at done
  split at done
  · rename_i allowed
    obtain ⟨⟨used,p⟩,exec,rfl⟩ := Option.map_eq_some_iff.mp done
    obtain ⟨_,_,_,_,_,full,gt,min,_⟩ := SwapArithmetic.accepted exec
    have eq := full rfl
    subst used
    cases m <;> exact ⟨allowed,exec,gt,min,rfl⟩
  · contradiction

/-- Project the asset movements of a router receipt. Outer moves use
    the actual decoded operands. Model the two inner transfers only for
    the directed swap at the designated pool. A quote has no moves. -/
def expand (v : Venue n) (address : Nat) : List Action → Option (List (Op n))
  | .move _ src dst asset amount :: rest => do
    let fromId ← CodeRouteLedger.account n src
    let toId ← CodeRouteLedger.account n dst
    return ⟨asset,.transfer fromId toId amount⟩ :: (← expand v address rest)
  | .child site desc receiver [amount,_] output :: rest => do
    guard (site = pc false v.base ∧ desc = descriptor false v.base ∧ receiver = address)
    let inner := IndexedSwap.transfers v.input v.output v.router v.vault v.router amount output
    return inner ++ (← expand v address rest)
  | [.child 1198 39 receiver [_,b,_,1] _] =>
    if receiver = address ∧ b = code v.base then some [] else none
  | [.record _ [_,_,_,_,_]] => some []
  | _ => none

theorem expanded (snap : Snapshot v e i address) (direct : Bool) :
    expand v address (expected e direct v.base q limit paid).actions =
      some (if direct then [] else Flows.route v.input v.output i v.router v.vault q paid) := by
  cases direct <;> cases h : v.base <;>
    simp [expected,expand,pc,descriptor,request,CodeC10RouteTable.swap,guard,
      CodeRouteLedger.account_val,snap.caller,snap.router,snap.pool,snap.assets,
      IndexedSwap.transfers,Flows.route,Venue.input,Venue.output,h]

def propose (v : Venue n) (address : Nat) (receipt : Option Receipt) :=
  receipt.bind fun out => expand v address out.actions

theorem proposed (ok : Verified f) (snap : Snapshot v e i address) (ready : Ready v e)
    (reply : Reply v address a (decide (m = .direct)) q limit)
    (direction : side m x = code v.base) :
    propose v address (stage f e a d m q x limit) =
      (SwapExecution.execute v.pool q limit true).map fun pair =>
        if m = .direct then [] else Flows.route v.input v.output i v.router v.vault q pair.2 := by
  rw [propose,evaluated ok snap ready reply direction]
  cases SwapExecution.execute v.pool q limit true with
  | none => rfl
  | some pair => simp only [Option.map_some,Option.bind_some,expanded snap,decide_eq_true_eq]

/-- Stage and apply the asset list atomically in the existing ledger
    model. No history writes or other host state are represented here. -/
def commit (auth : Admit n) (s : State n) (ops : Option (List (Op n))) :=
  (ops.bind (Ledger.run auth s)).getD s

variable {auth : Admit n} {s z : State n} {ops : Option (List (Op n))}

theorem backed (hs : Ledger.Backed s) : Ledger.Backed (commit auth s ops) := by
  cases ops with
  | none => exact hs
  | some batch => exact Ledger.batch_preserves auth batch hs

theorem rollback {before after : List (Op n)} {op : Op n} (planned : ops = some (before ++ op :: after))
    (pre : Ledger.run auth s before = some z) (fail : Ledger.step auth z op = none) :
    commit auth s ops = s := by
  rw [planned]
  exact Ledger.rollback pre fail

theorem rejected (ok : Verified f) (pool : e.field 18 = address)
    (reply : Reply v address a (decide (m = .direct)) q limit)
    (direction : side m x = code v.base) (failed : SwapExecution.execute v.pool q limit true = none) :
    stage f e a d m q x limit = none ∧
    commit auth s (propose v address (stage f e a d m q x limit)) = s := by
  rw [guarded ok pool reply direction,failed]
  simp [propose,commit]

/-- The four posted transfers debit and credit the trader exactly,
    leave the router flat and frame every uninvolved asset. For a valid
    bin index the same amounts are the pool's gross deposits and
    withdrawals, with fees counted separately from reserve changes. -/
theorem settled {path : Route} (via : path.via = true) (apart : SwapIntent.separate v path i = true)
    (ok : Verified f) (snap : Snapshot v e i address) (reply : Reply v address a false q limit)
    (direction : side (method path) x = code v.base)
    (done : stage f e a d (method path) q x limit = some r)
    (applied : (expand v address r.actions).bind (Ledger.run auth s) = some z) :
    Settlement v path ⟨i,q,limit,q,r.result⟩ s z ∧
    (BinIndex.Valid v.pool.ids v.pool.active v.pool.step →
      SwapExecution.Report v.pool q limit q r.result true ∧
      z.balance v.input i + (SwapExecution.deposits v.pool q + SwapExecution.fees v.pool q) =
        s.balance v.input i ∧
      z.balance v.output i = s.balance v.output i + SwapExecution.withdrawals v.pool q) := by
  have write := (CodeRouteBinding.routed via).1
  obtain ⟨_,exec,_,minimum,receipt⟩ := completed ok snap.pool
    (by rwa [decide_eq_false write]) direction done
  rw [receipt,decide_eq_false write,expanded snap] at applied
  have ran : Ledger.run auth s (Flows.route v.input v.output i v.router v.vault q r.result) =
      some z := applied
  obtain ⟨outside,middle⟩ := of_decide_eq_true apart
  obtain ⟨incoming,outgoing,other⟩ := Flows.route_balances v.different ran
  have debit := incoming i
  have credit := outgoing i
  simp only [ite_true,ite_eq_right outside,Nat.add_zero] at debit credit
  refine ⟨⟨incoming,outgoing,other,debit,credit,?_,?_,fun _ => debit,?_⟩,?_⟩
  · exact Nat.le_of_eq debit.symm
  · exact Nat.le_trans (Nat.add_le_add_left minimum _) (Nat.le_of_eq credit.symm)
  · exact fun h => Flows.router_flat v.different (middle h).1 (middle h).2 ran
  · intro valid
    have report := SwapExecution.execution valid exec
    rw [report.split,report.paidOut]
    exact ⟨report,debit,credit⟩

open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table rows)
open CodeC10RouteLink (Connected Target)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open MultiSigner (Directory)

/-- A priced router ticket is interpreted using the C10 public root
    and its checked pool destination. Pricing uses the resolved user's
    amount and minimum. This theorem does not authenticate a ticket. -/
structure PricedRoute (files : List Loaded) (table : Table) (router : Loaded)
    (v : Venue n) (path : Route) (ticket : Ticket) (quote : Quote n)
    (e : Inputs) (a : Answer) (address : Nat) : Prop where
  entry : CodeC10RouteTable.member router (method path) = true
  pool : ∃ cs, ((router.file,router.directory),cs) ∈ (rows files).zip table ∧
    ∃ c ∈ cs, Target c false v.base ∧ ∃ y ∈ files, ∃ t, CodeC10Chain.Destination router c y t ∧
      y.file.owner = "dlmm.dlmm_pool" ∧ t.method = CodeC10RouteLink.method false v.base
  parsed : CodeRouteBinding.read path ticket = some (quote.amount,(code v.base : Int),quote.minimum)
  full : quote.used = quote.amount
  output : 0 < quote.paid ∧ quote.minimum ≤ quote.paid
  receipt : ∀ depth,
    stage router.file e a depth (method path) quote.amount (code v.base) quote.minimum =
      some (expected e false v.base quote.amount quote.minimum quote.paid)
  ordered : ∀ depth,
    propose v address (stage router.file e a depth (method path) quote.amount (code v.base) quote.minimum) =
      some (SwapIntent.instructions v path quote)
  indexed : BinIndex.Valid v.pool.ids v.pool.active v.pool.step →
    SwapExecution.Report v.pool quote.amount quote.minimum quote.amount quote.paid true
  completed : ∀ auth s z, Ledger.run auth s (SwapIntent.instructions v path quote) = some z →
    Settlement v path quote s z

theorem priced {files : List Loaded} {table : Table} {router : Loaded} {path : Route}
    {ticket : Ticket} {quote : Quote n} {users : Directory} {ρ : Resolution n}
    (connected : Connected files table router) (via : path.via = true)
    (price : SwapIntent.price v path users ρ ticket = some quote)
    (snap : Snapshot v e quote.trader address) (ready : Ready v e)
    (reply : Reply v address a false quote.amount quote.minimum) :
    PricedRoute files table router v path ticket quote e a address := by
  obtain ⟨write,full,_⟩ := CodeRouteBinding.routed via
  obtain ⟨parsed,direction⟩ := CodeRouteBinding.words via price
  have valid := SwapIntent.priced price
  have used := valid.debit.2.2 full
  have exec := valid.executed
  rw [full,used] at exec
  have receipt (depth : Nat) :
      stage router.file e a depth (method path) quote.amount (code v.base) quote.minimum =
        some (expected e false v.base quote.amount quote.minimum quote.paid) := by
    rw [evaluated connected.code snap ready (by rwa [decide_eq_false write]) direction,
      decide_eq_false write,exec]
    rfl
  have listed : method path ∈ CodeRouteTable.methods := by cases method path <;> decide
  refine ⟨connected.roots _ listed,connected.children false v.base,parsed,used,valid.credit,
    receipt,?_,fun indexed => SwapExecution.execution indexed exec,fun _ _ _ ran => valid.settled ran⟩
  intro depth
  rw [propose,receipt,Option.bind_some,expanded snap,SwapIntent.instructions,ite_eq_left via,used]
  rfl

end SoraSwap.CodeC10RoutePool
