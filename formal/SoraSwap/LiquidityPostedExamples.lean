/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.LiquidityPosted
import SoraSwap.PostedExamples
import SoraSwap.SwapPostedExamples

/-!
A deposit creates a live bin, a swap changes the asset mix, and a full
withdrawal retires the bin. The vault has unrelated balances large enough
for a duplicate payment. These are synthetic tagged calls.
-/
namespace SoraSwap.LiquidityPostedExamples
open AssetPermitExamples (approve instantiate swap_order users resolve)
open SwapIntentExamples (direct amount received)
open SwapContinuityExamples (before blank fill)
open PostedExamples (allow Item selected call)
open PostedHistory (posted batch scan lookup)
open LiquidityPosted (State Manager Ready Route step)
open MultiSigner (Step Call)
open SignerTimeline (Population)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512

def unit := 10 ^ 28
def opening : Ledger.State 3 :=
  ⟨fun a => if a = 10 ∨ a = 11 then .closed else .absent,
   fun a => if a = 10 then 2 * amount else if a = 11 then 10 * unit else 0,
   fun a i => if a = 10 ∧ i ≠ 2 then amount else if a = 11 ∧ i = 0 then 6 * unit
     else if a = 11 ∧ i = 1 then 4 * unit else 0⟩

def market : SwapHistory.Market 3 :=
  ⟨before.asset,before.distinct,1,allow,opening,[5],by simp,[],by simp⟩

def manager : Manager 3 where
  pool := {SwapPostedExamples.pool with market, snapshot := fun _ => before}
  cfg := ⟨5,100000,2,1,fun _ j => if j = 0 then 0 else 2,10^26,10^27,by decide,by decide⟩
  identify raw := if raw = "position" then some (5,0) else
    if raw = "launchpad_executor" then some (5,1) else none
  name _ j := if j = 0 then "position" else "launchpad_executor"
  inverse := by
    intro raw k j eq
    split at eq
    · cases eq; exact Eq.symm (by assumption)
    · split at eq
      · cases eq; exact Eq.symm (by assumption)
      · contradiction
  launch := rfl
  assetOps _ := true
  base := rfl
  quote := rfl

def start : State 3 := ⟨market,LiquidityHistory.empty market blank⟩

theorem ready : Ready manager start := by
  have price : BinPrice.price 5 100000 = some (161051 * 10^23) := (AssetPermitQuotes.bin 0).2
  have init : BinCache.Projection.init 5 100000 = some blank := by
    rw [BinCache.Projection.init,price]
    rfl
  have backed : Ledger.Backed opening := by
    intro a
    by_cases h : a = 10
    · subst a; decide +kernel
    by_cases g : a = 11
    · subst a; decide +kernel
    · simp [opening,h,g]; rfl
  exact ⟨backed,.init (user := 0) rfl init (by decide)⟩

def seed : Item :=
  ⟨approve "dlmm.dlmm_pool" "seed_bin" Route.seed.signature.params
    [("position_id","position"),("bin_id","5"),("base_amount","0"),("quote_amount","6")]
    [.transfer (.fixed 11) .authority (.fixed 1) (.param "quote_amount")],
   [⟨11,.transfer 0 1 (6 * unit)⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def trade : Item :=
  ⟨direct,[⟨10,.transfer 0 1 amount⟩,⟨11,.transfer 1 0 received⟩],
    ⟨rfl,by decide,by simp [direct,AssetPermitExamples.swap,approve,AssetPermitExamples.request]⟩,
    swap_order⟩

def remove : Item :=
  ⟨approve "dlmm.dlmm_pool" "remove_position_liquidity" Route.remove.signature.params
    [("position_id","position"),("shares","6")]
    [.transfer (.fixed 10) (.fixed 1) .authority (.quoted amount),
     .transfer (.fixed 11) (.fixed 1) .authority (.quoted (4 * unit))],
   [⟨10,.transfer 1 0 amount⟩,⟨11,.transfer 1 0 (4 * unit)⟩],
   ⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def items := [seed,trade,remove]
def policy := PostedExamples.policy items
def fund := call seed
def two (item : Item) (auth : Ledger.Admit 3 := allow) : Call 3 :=
  let x := call item auth
  {x with inv := {x.inv with entry := {x.inv.entry with plan := .both (.write .transfer) (.write .transfer)}}}
def swap := two trade
def pay := two remove
def denied := two remove (fun _ o => decide (o.asset = 10))

theorem picked :
    lookup policy (batch fund) = some seed.approval ∧
    lookup policy (batch swap) = some trade.approval ∧
    lookup policy (batch pay) = some remove.approval := by
  have distinct : (policy.approvals.map PostedExamples.method).Nodup := by decide +kernel
  exact ⟨selected (items := items) (i := seed) distinct (.head _),
    selected (items := items) (i := trade) distinct (.tail _ (.head _)),
    selected (items := items) (i := remove) distinct (.tail _ (.tail _ (.head _)))⟩

open BinIndex (first last)
open BinCache.Projection (splice)

def cache : BinCache.Pool :=
  {blank with
    cache := fun x => if x = 5 then some (161051 * 10^23) else none
    count := 1
    next := splice blank.next false 5 first 5 last
    back := splice blank.back false (-5) (-last) (-5) (-first)}

theorem insert : BinCache.Projection.ensure blank 5 = some cache := by
  have price : BinPrice.price 5 100000 = some (161051 * 10^23) := (AssetPermitQuotes.bin 0).2
  simp only [BinCache.Projection.ensure,blank,price]
  rfl

def bin (q : Nat) : BinLedger.Bin := ⟨q,0,0,6 * unit,[⟨6 * unit,0,0⟩]⟩
def funded : State 3 :=
  ⟨LiquidityHistory.ensureKeys market 5 (by decide),
   LiquidityHistory.posted (LiquidityHistory.fresh start.now 5) 5 (bin 0) (bin (6 * unit))
     cache (Ledger.commit allow opening seed.ops)⟩
def traded : State 3 :=
  ⟨funded.market,SwapHistory.swapped funded.now before.pool amount
    (Ledger.commit allow funded.ledger trade.ops)⟩
def withdrawn (q tick : Nat) := Liquidity.Projection.remove
  (⟨q,0,0,6 * unit,[],⟨6 * unit,0,0⟩,[]⟩ : Liquidity.Side) (6 * unit) tick
def paid : State 3 :=
  ⟨LiquidityHistory.retireKeys market 5,
    LiquidityHistory.posted traded.now 5 (withdrawn amount (10^26)).1.bin
      (withdrawn (4 * unit) (10^27)).1.bin
      ((BinCache.Projection.retire traded.now.cache 5).getD cache)
      (Ledger.commit allow traded.ledger remove.ops)⟩

private theorem attached {α β : Type} {o : Option α} {x : α}
    (eq : o = some x) (f : {y // o = some y} → Option β) :
    o.attach.bind f = f ⟨x,eq⟩ := by subst o; rfl

private theorem execute_add {n : Nat} {c : Manager n} {s : State n}
    {actor : Fin n} {raw : String} {k : Int} {x y minimum price : Nat} {launch : Bool}
    {idx : BinCache.Pool} {t : Liquidity.Terms} {ops : List (Ledger.Op n)} {after : Ledger.State n}
    (p : LiquidityPosted.Pick c s actor raw (.add k x y minimum launch))
    (run : Ledger.run s.market.auth s.ledger ops = some after)
    (index : BinCache.Projection.ensure p.state.cache p.key = some idx)
    (found : idx.cache p.key = some price)
    (terms : Liquidity.Projection.accept (LiquidityPosted.request c p.state p.key x y minimum price)
        p.base.reserve p.quote.reserve p.base.total = some t)
    (ok : k = p.key ∧ Liquidity.Projection.route launch
        (decide (p.key = c.cfg.initial ∧ p.slot = c.cfg.reservedSlot))
        actor c.cfg.executor c.cfg.initial (LiquidityPosted.request c p.state p.key x y minimum price) = true ∧
        Liquidity.Projection.sized (p.base.current.shares + t.minted) = true ∧
        ops = LiquidityPosted.legs s.market actor s.market.vault x y) :
    (LiquidityPosted.execute p ops).bind (fun z => some z.val) =
      some ⟨LiquidityHistory.ensureKeys s.market p.key p.row.key,
        LiquidityHistory.posted p.state p.key (Liquidity.Projection.deposit p.base x t.fb t.minted).bin
          (Liquidity.Projection.deposit p.quote y t.fq t.minted).bin idx after⟩ := by
  simp only [LiquidityPosted.execute,Option.bind_eq_bind,attached run,attached index,attached found,
    attached terms,dite_eq_left ok]
  rfl

def place := (LiquidityPosted.pick manager start 0 "position" (.add 5 0 (6*unit) 0 false)).get (by rfl)

private def initialTerms : Liquidity.Request :=
  ⟨0,6*unit,10^26,10^27,161051*10^23,0,0,0,5,5⟩

private theorem new_pool (r : Liquidity.Request)
    (a : r.base = 0) (b : r.bin = r.active) (pos : r.quote > 0)
    (tick : Pricing.down r.quote 1 r.quoteTick = r.quote) (c : r.cap = 0) (d : r.minimum = 0) :
    Liquidity.Projection.accept r 0 0 0 = some ⟨r.quote,0,0⟩ := by
  have eq : Liquidity.Projection.terms r 0 0 0 = ⟨r.quote,0,0⟩ := by
    unfold Liquidity.Projection.terms
    simp [BinFees.value,a, Nat.mul_div_cancel _ (by rw [BinFees.scale_value]; decide : 0 < BinFees.scale)]
  unfold Liquidity.Projection.accept
  simp [eq,a,b,c,d,pos,tick,show Pricing.down 0 1 r.baseTick = 0 by simp [Pricing.down]]

private theorem terms_simple : Liquidity.Projection.accept initialTerms 0 0 0 =
    some ⟨6*unit,0,0⟩ :=
  new_pool initialTerms rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl

theorem created : step policy manager start (batch fund) = some funded := by
  have r : LiquidityPosted.route (batch fund).name = some .seed := rfl
  have v : LiquidityPosted.read manager seed.approval.ticket .seed =
      some ("position",.add 5 0 (6 * unit) 0 false) := rfl
  have no : (SwapIntent.route (batch fund).name).isSome = false := rfl
  simp only [step,no,Bool.false_eq_true,ite_false,picked.1,r,v,Option.bind_eq_bind,Option.bind_some]
  change (LiquidityPosted.execute place (batch fund).ops).bind (fun z => some z.val) = _
  have idx : BinCache.Projection.ensure place.state.cache place.key = some cache := by
    have one : place.key = 5 := rfl
    have two : place.state.cache = blank := rfl
    rw [one,two,insert]
  have found : cache.cache place.key = some (161051 * 10^23) := rfl
  have terms : Liquidity.Projection.accept
      (LiquidityPosted.request manager place.state place.key 0 (6*unit) 0 (161051 * 10^23))
      place.base.reserve place.quote.reserve place.base.total =
        some ⟨6*unit,0,0⟩ := by
    have req : LiquidityPosted.request manager place.state place.key 0 (6*unit) 0 (161051*10^23) =
        initialTerms := rfl
    have rb : place.base.reserve = 0 := rfl
    have rq : place.quote.reserve = 0 := rfl
    have t : place.base.total = 0 := rfl
    rw [req,rb,rq,t,terms_simple]
  have run : Ledger.run start.market.auth start.ledger (batch fund).ops =
      some (Ledger.commit allow opening seed.ops) := rfl
  rw [execute_add place run idx found terms (by decide +kernel)]
  simp only [Liquidity.Projection.deposit,BinFees.replace,BinFees.settle,BinFees.scale_value]
  rfl

theorem swapped : step policy manager funded (batch swap) = some traded := by
  have r : SwapIntent.route (batch swap).name = some .pool := rfl
  have fixed : SwapPosted.Fixed (LiquidityPosted.pool manager funded) .pool trade.approval.ticket :=
    by decide +kernel
  have body : SwapContinuity.step ((LiquidityPosted.pool manager funded).policy policy) funded.now
      (SwapPosted.item (batch swap) trade.approval) = some traded.now := by
    obtain ⟨_,_,_,_,issued⟩ := PostedHistory.lookup_iff.mp picked.2.1
    have paid : AssetPermit.Issued policy.network policy.users AssetSignatures.all policy.resolve
        policy.approvals trade.approval.ticket.key trade.approval.ticket.request trade.ops trade.approval :=
      by rw [issued.record.2.1,issued.record.2.2]; exact issued
    have current : SwapContinuity.agrees funded.market funded.now before = true := by decide +kernel
    have quote : SwapIntent.price before .pool users resolve direct.ticket = some fill := by
      apply Option.map_injective (f := fun (q : SwapIntent.Quote 3) => (q.trader,q.amount,q.minimum,q.used,q.paid))
        (by rintro ⟨a,b,c,d,e⟩ ⟨a',b',c',d',e'⟩ h; simp at h; obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h; rfl)
      decide +kernel
    exact SwapContinuity.step_iff.mpr ⟨_,.pool,fill,⟨paid,rfl,rfl,current,quote,rfl⟩,rfl,rfl⟩
  simp only [step,SwapPosted.step,picked.2.1,r,Option.bind_eq_bind,
    Option.bind_some,ite_eq_left fixed,body]
  rfl

theorem taken : step policy manager traded (batch pay) = some paid := by
  have r : LiquidityPosted.route (batch pay).name = some .remove := rfl
  have v : LiquidityPosted.read manager remove.approval.ticket .remove =
      some ("position",.remove (6 * unit)) := rfl
  have no : (SwapIntent.route (batch pay).name).isSome = false := rfl
  simp only [step,no,Bool.false_eq_true,ite_false,picked.2.2,r,v,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem refused :
    step policy manager paid (batch pay) = none ∧
    step policy {manager with assetOps := fun _ => false} start (batch fund) = none ∧
    LiquidityPosted.pick manager traded 2 "position" (.remove (6 * unit)) = none ∧
    LiquidityPosted.pick manager traded 0 "launchpad_executor" (.remove (6 * unit)) = none := by
  have no : (SwapIntent.route (batch pay).name).isSome = false := rfl
  have seedOnly : (SwapIntent.route (batch fund).name).isSome = false := rfl
  simp only [step,no,seedOnly,Bool.false_eq_true,ite_false,picked.1,picked.2.2]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem balances :
    funded.market.live = [5] ∧ (funded.now.inventory 5 false).reserve = 6 * unit ∧
    (traded.now.inventory 5 true).reserve = amount ∧
    (traded.now.inventory 5 false).reserve = 4 * unit ∧ paid.market.live = [] ∧
    paid.now.cache.cache 5 = none ∧ (paid.now.inventory 5 true).total = 0 ∧
    (paid.now.inventory 5 false).total = 0 ∧
    paid.ledger.balance 10 0 = amount ∧ paid.ledger.balance 11 0 = 6 * unit ∧
    paid.ledger.balance 10 1 = amount ∧ paid.ledger.balance 11 1 = 4 * unit :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def history (p : Population) : List (Step p 3) :=
  [.invoke fund,.invoke swap,.invoke denied,.invoke pay]

theorem rollback (p : Population) :
    (Ledger.run denied.inv.auth traded.ledger (denied.inv.ops.take 1)).isSome = true ∧
    Ledger.run denied.inv.auth traded.ledger denied.inv.ops = none ∧
    Ledger.commit denied.inv.auth traded.ledger denied.inv.ops = traded.ledger ∧
    posted opening (history p) = [batch fund,batch swap,batch pay] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem replay (p : Population) :
    scan (step policy manager) start (posted start.ledger (history p)) = some paid ∧
    MultiSigner.ledger start.ledger (history p) = paid.ledger := by
  refine ⟨?_,rfl⟩
  change scan _ _ (posted opening _) = _
  simp only [(rollback p).2.2.2,scan,created,swapped,taken,Option.bind_some]

theorem checked (p : Population) : LiquidityPosted.Checked policy manager start (history p) paid :=
  LiquidityPosted.verified ready (replay p).1

/-- The vault still has both assets, but the shares are gone. -/
theorem duplicate (p : Population) :
    (Ledger.run allow paid.ledger pay.inv.ops).isSome = true ∧
    scan (step policy manager) start
      (posted start.ledger (history p ++ [.invoke pay])) = none := by
  refine ⟨rfl,?_⟩
  rw [PostedHistory.append,(replay p).2,PostedHistory.scan_append,(replay p).1]
  have last : posted paid.ledger ([.invoke pay] : List (Step p 3)) = [batch pay] := rfl
  rw [last]
  simp only [Option.bind_some,scan,refused.1,Option.bind_none]

end SoraSwap.LiquidityPostedExamples
