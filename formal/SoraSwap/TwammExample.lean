/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TwammPool
import SoraSwap.LiquidityHistory

/-!
An inhabited example for the joint hook, router and pool assumptions.
The five synthetic accounts are the vault, router, hook, owner and LP.
Each amount below is a multiple of u, so the LP's position is above the
smallest size the pool accepts.
An LP seeds 1,000 units of each asset at unit price and receives 2,000
shares. The hook receives 200 base units, trades 100 at unit price with
a one percent fee, then pays the remaining 100 and the 99 quote units to
the owner. The LP redeems all shares and collects the fee after retirement.
-/
namespace SoraSwap.TwammExample
open TwammSlots.Projection (lookup empty)
open BinCache.Projection (ensure)

/-- One asset unit of the example, large enough for the smallest position. -/
abbrev u : Nat := 10^13

def auth : Ledger.Admit 5 := fun _ _ => true

def opening : Ledger.State 5 :=
  ⟨fun a => if a < 2 then .unlimited else .absent,
   fun a => if a < 2 then 1207*u else 0,
   fun a i => if a < 2 then
     (if i = 4 then 1000*u else if i = 3 then 200*u else if i = 1 then 7*u else 0)
     else 0⟩

theorem opening_backed : Ledger.Backed opening := by
  intro a
  by_cases registered : a < 2 <;> simp only [opening,registered,↓reduceIte] <;> decide

def asset (d : Bool) : Ledger.Asset := if d then 0 else 1

def market : SwapHistory.Market 5 :=
  ⟨asset, by decide, 0, auth, opening, [0], by simp, [0], fun _ h => h⟩

def venue : TwammCustody.Venue 5 := ⟨2,1,0,by decide,by decide⟩

def order : Twamm.Order := ⟨3,200*u,100*u,198*u,1,1,1,1,1⟩

def ticket : TwammCustody.Ticket venue :=
  ⟨3,order,rfl,by decide,0,1,by decide,
    ⟨0,1,0,by constructor <;> decide⟩⟩

def seed : List (Ledger.Op 5) := [⟨0,.transfer 4 0 (1000*u)⟩,⟨1,.transfer 4 0 (1000*u)⟩]

def origin := Ledger.commit auth opening seed

def deposit := Ledger.commit auth origin (TwammCustody.fund ticket)

def bin : BinLedger.Bin := ⟨1000*u,0,0,2000*u,[⟨2000*u,0,0⟩]⟩

def cache0 : BinCache.Pool :=
  ⟨100,0,10^28,0,fun _ => none,0,fun _ => BinIndex.last,fun _ => BinIndex.last⟩

def cache := (ensure cache0 0).getD cache0

def before : SwapHistory.State 5 :=
  ⟨cache,fun k _ => if k = 0 then bin else BinLedger.empty,deposit⟩

def emptyMarket : SwapHistory.Market 5 :=
  {market with live := [], included := by simp}

def config : LiquidityHistory.Config 5 :=
  ⟨0,100,4,1,fun _ _ => 4,1,1,by decide,by decide⟩

def stake : Liquidity.Request := ⟨1000*u,1000*u,1,1,10^28,10000,0,0,0,0⟩

def slot := LiquidityHistory.newSide BinLedger.empty

theorem minted : Liquidity.Projection.accept stake 0 0 0 = some ⟨2000*u,0,0⟩ ∧
    (Liquidity.Projection.deposit slot (1000*u) 0 (2000*u)).bin = bin := by
  simp [Liquidity.Projection.accept, Liquidity.Projection.terms, Liquidity.Projection.deposit,
    Pricing.down, BinFees.value, BinFees.scale_value, Liquidity.Side.bin, BinLedger.empty,
    LiquidityHistory.newSide, slot, stake, bin, BinLedger.Updates.issue,
    BinLedger.Updates.increase, BinFees.replace, BinFees.settle]
  decide

/-- Funding comes from one LP call and a transfer of the owner's scheduled
    input to the hook. Both assets use the very same ledger history. -/
theorem seeded : LiquidityHistory.History config emptyMarket market before := by
  let pool0 := LiquidityHistory.empty emptyMarket cache0
  let pool1 := LiquidityHistory.fresh pool0 0
  have init : LiquidityHistory.History config emptyMarket emptyMarket pool0 :=
    .init (user := 4) rfl rfl (by decide)
  have allocated : LiquidityHistory.History config emptyMarket emptyMarket pool1 :=
    .allocate init (by decide) (by decide)
  have row : LiquidityHistory.Row emptyMarket pool1 0 slot slot :=
    LiquidityHistory.fresh_row (by decide) (LiquidityHistory.preserved init).sound
  have call : LiquidityHistory.Deposit config pool1 cache slot.right.length stake 4 false :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide⟩
  have placed := LiquidityHistory.History.deposit (b := slot) (q := slot)
    (t := ⟨2000*u,0,0⟩) (after := origin) allocated row call minted.1
    (by decide) (by decide) rfl
  change LiquidityHistory.History config emptyMarket market
    (LiquidityHistory.posted pool1 0 (Liquidity.Projection.deposit slot (1000*u) 0 (2000*u)).bin
      (Liquidity.Projection.deposit slot (1000*u) 0 (2000*u)).bin cache origin) at placed
  rw [minted.2] at placed
  have stored : LiquidityHistory.store pool1.inventory 0 bin bin =
      fun k _ => if k = 0 then bin else BinLedger.empty := by
    funext k d
    cases d <;> by_cases eq : k = 0 <;>
      simp [pool1, pool0, LiquidityHistory.fresh, LiquidityHistory.empty,
        LiquidityHistory.posted, LiquidityHistory.store, eq]
  unfold LiquidityHistory.posted at placed
  rw [stored] at placed
  exact .swaps placed (.outside (x := 3) (y := 2) (q := 200*u) true .first
    (by decide) (by decide) rfl)

theorem funded : SwapHistory.Sound market before :=
  (LiquidityHistory.preserved seeded).sound.toSound

def pool : SwapExecution.Pool :=
  ⟨⟨true,none,none,0,0,0,10000,by decide⟩,fun _ => ⟨10^28,by decide,1000*u,1000*u⟩,
    [0],0,cache.back,10^28,by decide,0,64,by decide⟩

theorem snapshot : SwapHistory.Snapshot market before pool := by
  refine ⟨⟨rfl,rfl,rfl,rfl,?_⟩,?_⟩
  · intro k price present
    have member := (funded.index.members k).mp (Option.isSome_iff_exists.mpr ⟨_,present⟩)
    have zero : k = 0 := List.mem_singleton.mp member
    subst k
    have cached : before.cache.cache 0 = some (10^28) := rfl
    exact Option.some.inj (cached.symm.trans present)
  · intro k hk
    have zero : k = 0 := List.mem_singleton.mp hk
    subst k; exact ⟨rfl,rfl⟩

def slots := TwammSlots.Projection.run empty [(.place 7 3,true)]

def schedule : TwammTick.Projection.Book :=
  ⟨true,false,true,0,1,1,1,1,lookup slots,fun _ => order,fun _ => Twamm.initial order,
    fun _ => 1,true,fun _ => 99*u⟩

def scan : TwammTick.Snapshot schedule :=
  ⟨slots,TwammSlots.reachable [(.place 7 3,true)],rfl,rfl,fun _ _ => rfl,by decide⟩

def orders : TwammCustody.Book venue := [(ticket,Twamm.initial order)]

def remaining : TwammCustody.Book venue :=
  [(ticket,TwammPool.filled pool order (Twamm.initial order) 1 (99*u))]

def routed := Ledger.commit auth deposit (Flows.route 0 1 2 1 0 (100*u) (99*u))

def after := SwapHistory.swapped before pool (100*u) routed

theorem scheduled : TwammCustody.History venue origin orders before.ledger :=
  .schedule (auth := auth) ticket .empty rfl

theorem bound : TwammPool.Bound market venue := ⟨rfl, by decide⟩

theorem routes : TwammPool.Batch market venue schedule 1
    (TwammTick.Projection.batch schedule 1) orders before remaining after := by
  have slice : TwammPool.Slice market before pool schedule 7 ticket :=
    ⟨snapshot,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact TwammPool.Batch.fill (pick := ⟨1,7⟩) (left := []) (right := []) (rest := [])
    (after := routed) ticket pool slice rfl rfl .done

def payments := remaining.flatMap TwammHistory.payouts

theorem grants : TwammHistory.Granted auth routed payments := by
  change TwammHistory.Granted auth routed
    [⟨0,.transfer 2 3 (100*u)⟩,⟨1,.transfer 2 3 (99*u)⟩]
  exact ⟨rfl,fun _ _ => ⟨rfl,fun _ _ => trivial⟩⟩

/-- A positive fill, a cancellation and a claim on the very same ledger.
The router retains its original seven units and neither output is counted twice. -/
theorem settled :
    ∃ l, Ledger.run auth routed payments = some l ∧
      Ledger.Backed l ∧ TwammHistory.Settled origin remaining l ∧
      SwapHistory.Sound market {after with ledger := l} ∧
      LiquidityHistory.History config emptyMarket market {after with ledger := l} ∧
      l.balance 0 3 = 100*u ∧ l.balance 1 3 = 299*u ∧
      l.balance 0 0 = 1100*u ∧ l.balance 1 0 = 901*u ∧
      l.balance 0 1 = 7*u ∧ l.balance 1 1 = 7*u := by
  have safe : ∀ t ∈ orders.map Prod.fst, TwammPool.Eligible market t := by
    intro t mem
    have eq : t = ticket := List.mem_singleton.mp mem
    subst t
    exact ⟨by decide,⟨true,rfl⟩,⟨false,rfl⟩⟩
  obtain ⟨l,run,paid,poolHistory,backed⟩ :=
    (TwammPool.exit_with_pool funded bound scan scheduled safe routes).mp grants
  have value : l = Ledger.commit auth routed payments := by
    change Ledger.run auth routed payments = some l at run
    rw [Ledger.commit,run]; rfl
  have joint := LiquidityHistory.History.swaps seeded poolHistory
  refine ⟨l,run,LiquidityHistory.ledger_backed joint opening_backed,paid,backed,joint,?_⟩
  rw [value]
  decide

def exited := Ledger.commit auth routed payments

def baseSide : Liquidity.Side := ⟨1099*u,u,10^28 / 2000,2000*u,[],⟨2000*u,0,0⟩,[]⟩

def quoteSide : Liquidity.Side := ⟨901*u,0,0,2000*u,[],⟨2000*u,0,0⟩,[]⟩

def redeemedBase : Liquidity.Side := ⟨0,u,10^28 / 2000,0,[],⟨0,10^28 / 2000,u⟩,[]⟩

def redeemedQuote : Liquidity.Side := ⟨0,0,0,0,[],⟨0,0,0⟩,[]⟩

def redeemedLedger := Ledger.commit auth exited [⟨0,.transfer 0 4 (1099*u)⟩,⟨1,.transfer 0 4 (901*u)⟩]

def retired := (BinCache.Projection.retire after.cache 0).getD after.cache

def removed : SwapHistory.State 5 :=
  LiquidityHistory.posted {after with ledger := exited} 0
    redeemedBase.bin redeemedQuote.bin retired redeemedLedger

theorem redeem :
    LiquidityHistory.History config emptyMarket emptyMarket removed ∧
    Ledger.Backed redeemedLedger ∧ redeemedLedger.balance 0 0 = u ∧
    redeemedLedger.balance 1 0 = 0 ∧ removed.cache.count = 0 := by
  obtain ⟨l,run,_,_,_,hist,_⟩ := settled
  have value : l = exited := by
    unfold exited
    rw [Ledger.commit, run]
    rfl
  rw [value] at hist
  have row : LiquidityHistory.Row market {after with ledger := exited} 0 baseSide quoteSide :=
    ⟨by decide,rfl,rfl,rfl⟩
  have ok : Liquidity.Projection.withdraw baseSide quoteSide (2000*u) 1 1 =
      some ((redeemedBase,1099*u),(redeemedQuote,901*u)) := by
    simp [Liquidity.Projection.withdraw,Liquidity.Projection.remove, baseSide, quoteSide,
      redeemedBase, redeemedQuote, BinFees.replace, BinFees.settle, BinFees.scale_value,
      Pricing.down, BinLedger.Updates.retire, BinLedger.Updates.decrease]
    decide
  have approved : TwammHistory.Granted auth exited
      [⟨0,.transfer 0 4 (1099*u)⟩,⟨1,.transfer 0 4 (901*u)⟩] :=
    ⟨rfl,fun _ _ => ⟨rfl,fun _ _ => trivial⟩⟩
  obtain ⟨c,last,index,payment,redemption,_⟩ := LiquidityHistory.redeem_funded
    (shares := 2000*u) (owner := 4) (x := (redeemedBase,1099*u)) (y := (redeemedQuote,901*u))
    hist row rfl (by decide) ok approved
  have gone : c = retired := Option.some.inj (index.symm.trans rfl)
  have bal : last = redeemedLedger := Option.some.inj (payment.symm.trans rfl)
  rw [gone,bal] at redemption
  exact ⟨redemption,LiquidityHistory.ledger_backed redemption opening_backed,by decide⟩

def paidBase : Liquidity.Side := ⟨0,0,10^28 / 2000,0,[],⟨0,10^28 / 2000,0⟩,[]⟩

def finalLedger := Ledger.commit auth redeemedLedger [⟨0,.transfer 0 4 u⟩]

def finished : SwapHistory.State 5 :=
  LiquidityHistory.posted removed 0 paidBase.bin redeemedQuote.bin retired finalLedger

/-- The last LP receives all 1,099 base and 901 quote reserve units.
    The one base unit of fees belongs to that LP after the key has gone
    from the live price cache. Neither side retains any unclaimed unit. -/
theorem fee_after_retirement :
    LiquidityHistory.History config emptyMarket emptyMarket finished ∧
    Ledger.Backed finalLedger ∧ finalLedger.balance 0 4 = 1100*u ∧
    finalLedger.balance 1 4 = 901*u ∧ finalLedger.balance 0 0 = 0 ∧
    finalLedger.balance 1 0 = 0 ∧ finalLedger.balance 0 3 = 100*u ∧
    finalLedger.balance 1 3 = 299*u := by
  have row : LiquidityHistory.Row emptyMarket removed 0 redeemedBase redeemedQuote :=
    ⟨by decide,rfl,rfl,rfl⟩
  have ok : Liquidity.Projection.collectPair redeemedBase redeemedQuote 1 1 =
      ((paidBase,u),(redeemedQuote,0)) := by
    simp [Liquidity.Projection.collectPair,Liquidity.Projection.claim,paidBase,redeemedBase,
      redeemedQuote, BinFees.collect, BinFees.payout, BinFees.settle, BinFees.scale_value, Pricing.down]
  refine ⟨?_,Ledger.batch_preserves _ _ redeem.2.1,by decide⟩
  exact LiquidityHistory.History.claim (owner := 4) (after := finalLedger)
    (x := (paidBase,u)) (y := (redeemedQuote,0)) redeem.1 row rfl ok (by decide) rfl

end SoraSwap.TwammExample
