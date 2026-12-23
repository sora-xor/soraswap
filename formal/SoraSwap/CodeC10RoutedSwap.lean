/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10RoutePool
import SoraSwap.CodeC10PoolSwap

/-!
Compose the C10 router and pool evaluators at the three decoded child
sites. The router observes only the child's scalar reply. Keep the
child's transfers, fee inventory and cursor provisional until all four
transfers have been admitted.
-/
namespace SoraSwap.CodeC10RoutedSwap
open CodeC10Image (File)
open CodeC10Policy (Loaded)
open CodeC10Pool (Checked)
open CodeC10PoolSwap (quotePlan prepare cursor updated)
open CodeC10RouteEval (stage pc descriptor)
open CodeC10RoutePool (Reply expand)
open CodeQuoteEval (Inputs)
open CodeRoutePrograms (side code request)
open CodeRouteEval (Answer Receipt)
open CodeRouteTable (Method)
open FillHeap (Allocated Heap)
open FillReader (Reg)
open SwapIntent (Venue Route Settlement)
open SwapFees (Inventory Linked)
open SwapExecution (execute)
open Ledger (State Admit)

variable {n : Nat} {v : Venue n} {e u : Inputs} {i : Fin n} {router pool : Loaded}
  {b q limit address d : Nat} {old : Heap} {reg : Reg} {stock : Inventory}
  {m : Method} {x : Int} {r : Receipt}

/-- Accept only a single returned quantity and no actions from a view. -/
def read (f : File) (u : Inputs) (v : Venue n) (b : Nat) (old : Heap) (q limit : Nat) :=
  (CodePoolEval.view f u (quotePlan f v.pool b old) q (code v.base) limit true).bind fun out =>
    match out.values,out.actions with
    | [paid],[] => some paid
    | _,_ => none

def answer (f : File) (u : Inputs) (v : Venue n) (address b : Nat)
    (old : Heap) (reg : Reg) (stock : Inventory) : Answer := fun site desc receiver args =>
  if receiver = address then
    match site,desc,args with
    | 1198,39,[q,dir,limit,1] =>
      if dir = code v.base then read f u v b old q limit else none
    | 1539,41,[q,limit] =>
      if v.base then (prepare f u v b q limit true old reg stock).map fun z => z.1.result
      else none
    | 1642,43,[q,limit] =>
      if v.base then none else (prepare f u v b q limit true old reg stock).map fun z => z.1.result
    | _,_,_ => none
  else none

theorem reply (ok : Checked pool) (snap : CodePoolExecution.Snapshot v u v.router)
    (region : Allocated b) (linked : Linked v.pool stock)
    (address : Nat) (old : Heap) (reg : Reg) (direct : Bool) (q limit : Nat) :
    Reply v address (answer pool.file u v address b old reg stock) direct q limit := by
  have view : read pool.file u v b old q limit = (execute v.pool q limit true).map Prod.snd := by
    unfold read
    have dir : (code v.base : Int) = (if v.pool.cfg.baseInput then 1 else 0) := by
      unfold Venue.base code
      cases v.pool.cfg.baseInput <;> rfl
    rw [dir]
    rw [CodeC10PoolSwap.quote ok snap.links region]
    cases execute v.pool q limit true <;> rfl
  have swap := CodeC10PoolSwap.prepared ok snap region linked q limit true old reg
  cases direct <;> cases h : v.base <;>
    simp [Reply,answer,pc,descriptor,request,CodeC10RouteTable.swap,h,view,swap,
      Option.map_map,Function.comp_def,CodePoolLedger.plan]

theorem agreement (routes : CodeC10RouteTable.Verified router.file) (ok : Checked pool)
    (poolAddr : e.field 18 = address) (snap : CodePoolExecution.Snapshot v u v.router)
    (region : Allocated b) (linked : Linked v.pool stock)
    (write : m ≠ .direct) (direction : side m x = code v.base)
    (direct : side .direct x = code v.base) :
    let a := answer pool.file u v address b old reg stock
    (stage router.file e a d .direct q x limit).map Receipt.result =
      (stage router.file e a d m q x limit).map Receipt.result :=
  CodeC10RoutePool.agreement routes poolAddr (reply ok snap region linked _ _ _ _ _ _)
    (reply ok snap region linked _ _ _ _ _ _) write direction direct

/-- The two inner transfers in the expanded router trace are precisely
    the decoded pool operations for the result it actually returned. -/
theorem child (routes : CodeC10RouteTable.Verified router.file) (ok : Checked pool)
    (outer : CodeRoutePool.Snapshot v e i address)
    (inner : CodePoolExecution.Snapshot v u v.router)
    (region : Allocated b) (linked : Linked v.pool stock)
    (write : m ≠ .direct) (direction : side m x = code v.base)
    (done : stage router.file e (answer pool.file u v address b old reg stock)
      d m q x limit = some r) :
    ∃ a, prepare pool.file u v b q limit true old reg stock =
        some (a,cursor v.pool q,updated v.pool q stock) ∧ a.result = r.result ∧
      expand v address r.actions = some
        (⟨v.input,.transfer i v.router q⟩ :: a.ops ++
          [⟨v.output,.transfer v.router i r.result⟩]) := by
  obtain ⟨_,exec,_,_,receipt⟩ := CodeC10RoutePool.completed routes outer.pool
    (reply ok inner region linked _ _ _ _ _ _) direction done
  refine ⟨CodePoolLedger.plan v v.router q (q,r.result),?_,rfl,?_⟩
  · rw [CodeC10PoolSwap.prepared ok inner region linked,exec]
    rfl
  · rw [show r.actions = _ from congrArg Receipt.actions receipt,decide_eq_false write,
        CodeC10RoutePool.expanded outer]
    rfl

/-- The caller supplies a routed method. A failed child, rejected router
    stage or ledger failure leaves the three state components unchanged. -/
def commit (router pool : File) (e u : Inputs) (v : Venue n) (address b : Nat)
    (old : Heap) (reg : Reg) (stock : Inventory) (d : Nat) (m : Method) (q : Nat)
    (x : Int) (limit : Nat) (auth : Admit n) (s : State n) :=
  (do
    guard (m ≠ Method.direct)
    let out ← stage router e (answer pool u v address b old reg stock) d m q x limit
    let ops ← expand v address out.actions
    let (_,last,next) ← prepare pool u v b q limit true old reg stock
    let z ← Ledger.run auth s ops
    return (z,last,next)).getD (s,v.pool.active,stock)

variable {auth : Admit n} {s z : State n} {path : Route}

theorem commitExact (routes : CodeC10RouteTable.Verified router.file) (ok : Checked pool)
    (outer : CodeRoutePool.Snapshot v e i address)
    (inner : CodePoolExecution.Snapshot v u v.router)
    (region : Allocated b) (linked : Linked v.pool stock)
    (write : m ≠ .direct) (direction : side m x = code v.base) :
    commit router.file pool.file e u v address b old reg stock d m q x limit auth s =
      (if CodeRouteEval.Allowed e q (code v.base) then
        (execute v.pool q limit true).bind fun pair =>
          (Ledger.run auth s (Flows.route v.input v.output i v.router v.vault q pair.2)).map
            fun ledger => (ledger,cursor v.pool q,updated v.pool q stock)
      else none).getD (s,v.pool.active,stock) := by
  rw [commit,CodeC10RoutePool.guarded routes outer.pool
    (reply ok inner region linked _ _ _ _ _ _) direction,decide_eq_false write]
  have h : (guard (m ≠ Method.direct) : Option Unit) = some () := by simp [guard,write]
  simp only [h,Option.bind_eq_bind,Option.bind_some]
  split
  · rw [CodeC10PoolSwap.prepared ok inner region linked]
    cases execute v.pool q limit true with
    | none => rfl
    | some pair =>
      simp only [Option.map_some,Option.bind_some,CodeC10RoutePool.expanded outer,Bool.false_eq_true,ite_false]
      cases Ledger.run auth s (Flows.route v.input v.output i v.router v.vault q pair.2) <;> rfl
  · rfl


theorem rollback (routes : CodeC10RouteTable.Verified router.file) (ok : Checked pool)
    (outer : CodeRoutePool.Snapshot v e i address)
    (inner : CodePoolExecution.Snapshot v u v.router)
    (region : Allocated b) (linked : Linked v.pool stock)
    (write : m ≠ .direct) (direction : side m x = code v.base)
    (failed : ¬CodeRouteEval.Allowed e q (code v.base) ∨
      ((execute v.pool q limit true).bind fun pair =>
        Ledger.run auth s (Flows.route v.input v.output i v.router v.vault q pair.2)) = none) :
    commit router.file pool.file e u v address b old reg stock d m q x limit auth s =
      (s,v.pool.active,stock) := by
  rw [commitExact routes ok outer inner region linked write direction]
  split
  · rename_i guard
    have none := failed.resolve_left (not_not_intro guard)
    cases h : execute v.pool q limit true with
    | none => rfl
    | some pair => rw [h,Option.bind_some] at none; rw [Option.bind_some,none]; rfl
  · rfl

theorem settlement (routes : CodeC10RouteTable.Verified router.file) (ok : Checked pool)
    (outer : CodeRoutePool.Snapshot v e i address)
    (inner : CodePoolExecution.Snapshot v u v.router)
    (region : Allocated b) (linked : Linked v.pool stock)
    (via : path.via = true) (apart : SwapIntent.separate v path i = true)
    (direction : side (CodeRouteBinding.method path) x = code v.base)
    (done : stage router.file e (answer pool.file u v address b old reg stock)
      d (CodeRouteBinding.method path) q x limit = some r)
    (applied : (expand v address r.actions).bind (Ledger.run auth s) = some z) :
    commit router.file pool.file e u v address b old reg stock d
      (CodeRouteBinding.method path) q x limit auth s =
        (z,cursor v.pool q,updated v.pool q stock) ∧
    Settlement v path ⟨i,q,limit,q,r.result⟩ s z ∧
    SwapExecution.Report v.pool q limit q r.result true ∧
    z.balance v.input i + (SwapExecution.deposits v.pool q + SwapExecution.fees v.pool q) =
      s.balance v.input i ∧
    z.balance v.output i = s.balance v.output i + SwapExecution.withdrawals v.pool q := by
  have write := (CodeRouteBinding.routed via).1
  obtain ⟨paid,report⟩ := CodeC10RoutePool.settled via apart routes outer
    (reply ok inner region linked _ _ _ _ _ _) direction done applied
  obtain ⟨allowed,exec,_,_,receipt⟩ := CodeC10RoutePool.completed routes outer.pool
    (reply ok inner region linked _ _ _ _ _ _) direction done
  refine ⟨?_,paid,report inner.links⟩
  rw [receipt,decide_eq_false write,CodeC10RoutePool.expanded outer] at applied
  have ran : Ledger.run auth s (Flows.route v.input v.output i v.router v.vault q r.result) =
      some z := applied
  rw [commitExact routes ok outer inner region linked write direction,ite_eq_left allowed,
    exec,Option.bind_some,ran]
  rfl

open CodeC10Dispatch (Table rows)
open CodeC10RouteLink (Connected Target)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open MultiSigner (Directory)

/-- Every routed descriptor has a checked pool destination. For every
    admissible child snapshot its evaluation supplies the required reply. -/
def Bound (files : List Loaded) (table : Table) :=
  ∀ router ∈ files, router.file.owner = CodeC10RouteTable.owner →
    Connected files table router ∧
    ∀ direct base, ∃ cs, ((router.file,router.directory),cs) ∈ (rows files).zip table ∧
      ∃ c ∈ cs, Target c direct base ∧ ∃ y ∈ files, ∃ t, CodeC10Chain.Destination router c y t ∧
        t.method = CodeC10RouteLink.method direct base ∧ Checked y ∧
        ∀ {n} (v : Venue n) (u : Inputs) (b : Nat) (stock : Inventory), v.base = base →
          CodePoolExecution.Snapshot v u v.router → Allocated b → Linked v.pool stock →
          ∀ address old reg q limit,
            Reply v address (answer y.file u v address b old reg stock) direct q limit

variable {files : List Loaded} {table : Table}

theorem bound {roles : List AssetAccess.Entry} (pools : CodeC10Pool.Bundle files roles)
    (routers : CodeC10RouteLink.All files table) : Bound files table := by
  intro router mem name
  have connected := routers router mem name
  refine ⟨connected,?_⟩
  intro direct base
  obtain ⟨cs,row,c,hit,site,y,inside,t,dest,owner,method⟩ := connected.children direct base
  have ok := pools.all y inside owner
  exact ⟨cs,row,c,hit,site,y,inside,t,dest,method,ok,fun _ _ _ _ _ snap alloc stock a h r =>
    reply ok snap alloc stock a h r direct⟩


theorem priced (binding : Bound files table) (mem : router ∈ files)
    (name : router.file.owner = CodeC10RouteTable.owner)
    {ticket : Ticket} {quote : SwapIntent.Quote n} {users : Directory} {ρ : Resolution n}
    (via : path.via = true) (price : SwapIntent.price v path users ρ ticket = some quote)
    (outer : CodeRoutePool.Snapshot v e quote.trader address) (ready : CodeRoutePool.Ready v e)
    (inner : CodePoolExecution.Snapshot v u v.router)
    (region : Allocated b) (linked : Linked v.pool stock) (old : Heap) (reg : Reg) :
    ∃ cs, ((router.file,router.directory),cs) ∈ (rows files).zip table ∧
      ∃ c ∈ cs, Target c false v.base ∧ ∃ y ∈ files, ∃ t, CodeC10Chain.Destination router c y t ∧
        t.method = CodeC10RouteLink.method false v.base ∧ Checked y ∧
        CodeC10RoutePool.PricedRoute files table router v path ticket quote e
          (answer y.file u v address b old reg stock) address := by
  obtain ⟨connected,children⟩ := binding router mem name
  obtain ⟨cs,row,c,hit,site,y,inside,t,dest,method,ok,exec⟩ := children false v.base
  exact ⟨cs,row,c,hit,site,y,inside,t,dest,method,ok,CodeC10RoutePool.priced
    connected via price outer ready (exec v u b stock rfl inner region linked _ _ _ _ _)⟩


end SoraSwap.CodeC10RoutedSwap
