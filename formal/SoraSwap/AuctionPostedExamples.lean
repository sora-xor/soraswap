/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionPosted
import SoraSwap.PostedExamples

/-!
A synthetic bid for two units can be cancelled, or it can remain open
against a one-unit ask. The closed epoch pays one unit of base before
returning one unit of quote. A denied refund rolls back the base transfer.
The surplus would cover the same two payments twice.
-/
namespace SoraSwap.AuctionPostedExamples
open AssetPermitExamples (approve instantiate)
open PostedExamples (Item call selected allow)
open AuctionPosted (Manager State Route Ready step)
open AuctionBook.Projection (Config Book Row configure submit slots release)
open AuctionClose.Projection (close)
open MultiSigner (Step)
open PostedHistory (batch posted scan lookup)
open SignerTimeline (Population)

set_option exponentiation.threshold 512

def unit := 10 ^ 28

def pool : AuctionClose.Pool 3 := ⟨1,10,20,by decide⟩
def cfg : Config :=
  ⟨7,0,1,5,2,⟨1000000,1000000,1,some 0,some 0⟩,fun _ => false⟩

def origin : Ledger.State 3 :=
  ⟨fun a => if a = 10 ∨ a = 20 then .closed else .absent,
   fun a => if a = 10 then 3 * unit else if a = 20 then 4 * unit else 0,
   fun a i => if a = 10 then (if i = 1 then 2 * unit else if i = 2 then unit else 0)
              else if a = 20 ∧ i ≠ 2 then 2 * unit else 0⟩

theorem backed : Ledger.Backed origin := by
  intro a
  by_cases base : a = 10
  · subst a; decide +kernel
  by_cases quote : a = 20
  · subst a; decide +kernel
  simp [origin,base,quote]; rfl

def active : Manager 3 where
  address := "batch_amm.epoch_auction"
  pool := pool
  origin := origin
  phase := .active cfg false
  identify := fun raw => if raw = "bid" then some 8 else if raw = "ask" then some 9 else none
  name := fun id => if id = 8 then "bid" else "ask"
  inverse := by
    intro raw id found
    split at found
    · cases found; exact (by assumption : raw = "bid").symm
    · split at found
      · cases found; exact (by assumption : raw = "ask").symm
      · contradiction
  now := fun t => if t.method = "submit_order" then 1 else 3
  assetOps := fun _ => true

def bid : Item :=
  ⟨approve "batch_amm.epoch_auction" "submit_order" Route.submit.signature.params
    [("order_id","bid"),("side","1"),("amount","2"),("limit_tick","1000000")]
    [.transfer (.fixed 20) .authority (.fixed 1) (.param "amount")],
   [⟨20,.transfer 0 1 (2 * unit)⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def cancel : Item :=
  ⟨approve "batch_amm.epoch_auction" "cancel_order" Route.cancel.signature.params [("order_id","bid")]
    [.transfer (.fixed 20) (.fixed 1) .authority (.quoted (2 * unit))],
   [⟨20,.transfer 1 0 (2 * unit)⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def settle : Item :=
  ⟨approve "batch_amm.epoch_auction" "settle_order" Route.settle.signature.params [("order_id","bid")]
    [.transfer (.fixed 10) (.fixed 1) .authority (.quoted unit),
     .transfer (.fixed 20) (.fixed 1) .authority (.quoted unit)],
   [⟨10,.transfer 1 0 unit⟩,⟨20,.transfer 1 0 unit⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def items := [bid,cancel,settle]
def policy := PostedExamples.policy items
def fund := call bid
def refund := call cancel
def pay := call settle

theorem picked :
    lookup policy (batch fund) = some bid.approval ∧
    lookup policy (batch refund) = some cancel.approval ∧
    lookup policy (batch pay) = some settle.approval := by
  have distinct : (policy.approvals.map PostedExamples.method).Nodup := by decide +kernel
  exact ⟨selected distinct (.head _),selected distinct (.tail _ (.head _)),
    selected distinct (.tail _ (.tail _ (.head _)))⟩

def blank : Book 3 := ⟨[],fun _ => none,[],0⟩
def first : Row 3 := ⟨8,0,⟨true,2,1000000,1⟩⟩
def second : Row 3 := ⟨9,2,⟨false,1,1000000,1⟩⟩
def opened : State 3 := ⟨origin,1,blank,[]⟩
def funded : State 3 :=
  ⟨Ledger.commit allow origin fund.inv.ops,1,AuctionBook.Projection.insert blank first,[]⟩
def cancelled : State 3 :=
  ⟨Ledger.commit allow funded.ledger refund.inv.ops,3,release funded.book 0 first,[]⟩

theorem initial : Ready active opened :=
  ⟨backed,AuctionBook.Reachable.openEpoch
    (show configure cfg (0 : Fin 3) 0 false 6 2 1 = some blank from rfl)⟩

theorem active_steps :
    step policy active opened (batch fund) = some funded ∧
    step policy active funded (batch refund) = some cancelled ∧
    step policy active cancelled (batch refund) = none ∧
    step policy {active with now := fun _ => 4} cancelled (batch fund) = none ∧
    step policy {active with now := fun _ => 5} funded (batch refund) = none ∧
    step policy {active with phase := .active cfg true} opened (batch fund) = none := by
  simp only [step,picked.1,picked.2.1,Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def orders (p : Population) : List (Step p 3) := [.invoke fund,.invoke refund]

theorem revoked (p : Population) : AuctionPosted.Checked policy active opened (orders p) cancelled := by
  have ok : posted opened.ledger (orders p) = [batch fund,batch refund] := rfl
  apply AuctionPosted.verified initial
  simp only [ok,scan,active_steps.1,active_steps.2.1,Option.bind_some]

def ask : Ledger.Op 3 := ⟨10,.transfer 2 1 unit⟩
def opening := Ledger.commit allow funded.ledger [ask]
def both := AuctionBook.Projection.insert funded.book second
def archive : AuctionArchives.Archive 3 :=
  ⟨cfg,both,⟨2,1000000,1,2,1,some 0,some 0⟩⟩

def manager : Manager 3 := {active with phase := .closed [archive], now := fun _ => 6}
def start : State 3 := ⟨opening,5,blank,[]⟩

theorem ready : Ready manager start := by
  have one : AuctionBook.Reachable pool cfg origin funded.book funded.ledger :=
    .place (show AuctionBook.Reachable pool cfg origin blank origin from initial.2)
      (show submit pool cfg allow origin blank 0 false 1 8 1 2 1000000 =
        some (funded.book,funded.ledger) from rfl)
  have two : AuctionBook.Reachable pool cfg origin both opening :=
    .place one (show submit pool cfg allow funded.ledger funded.book 2 false 2 9 2 1 1000000 =
      some (both,opening) from rfl)
  have closed : close cfg.grid (slots both) false 1 5 5 = some ⟨some (archive.epoch,5),false⟩ := rfl
  exact ⟨Ledger.batch_preserves allow [ask] (Ledger.batch_preserves allow fund.inv.ops backed),
    AuctionArchives.archive (a := archive) (AuctionArchives.start pool origin) two closed
      (by intro b mem; contradiction)⟩

def paid : State 3 := ⟨Ledger.commit allow opening pay.inv.ops,6,blank,[8]⟩

theorem settlement :
    step policy manager start (batch pay) = some paid ∧
    step policy manager paid (batch pay) = none ∧
    step policy {manager with assetOps := fun _ => false} start (batch pay) = none ∧
    step policy {manager with now := fun _ => 4} start (batch pay) = none ∧
    step policy manager start (batch refund) = none ∧
    step policy active funded (batch pay) = none := by
  simp only [step,picked.2.2,picked.2.1,Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def denied := call settle (fun _ op => op.asset == 10)

def history (p : Population) : List (Step p 3) := [.invoke denied,.invoke pay]

theorem rollback (p : Population) :
    (Ledger.step denied.inv.auth opening ⟨10,.transfer 1 0 unit⟩).isSome = true ∧
    Ledger.run denied.inv.auth opening denied.inv.ops = none ∧
    Ledger.commit denied.inv.auth opening denied.inv.ops = opening ∧
    posted opening (history p) = [batch pay] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem replay (p : Population) :
    scan (step policy manager) start (posted start.ledger (history p)) = some paid ∧
    MultiSigner.ledger start.ledger (history p) = paid.ledger := by
  refine ⟨?_,rfl⟩
  change scan _ _ (posted opening _) = _
  simp only [(rollback p).2.2.2,scan,settlement.1,Option.bind_some]

theorem checked (p : Population) : AuctionPosted.Checked policy manager start (history p) paid :=
  AuctionPosted.verified ready (replay p).1

theorem balances :
    paid.ledger.balance 10 0 = unit ∧ paid.ledger.balance 20 0 = unit ∧
    paid.ledger.balance 10 1 = 2 * unit ∧ paid.ledger.balance 20 1 = 3 * unit ∧
    AuctionArchives.total paid.paid [archive] = (0,unit) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem duplicate (p : Population) :
    (Ledger.run allow paid.ledger pay.inv.ops).isSome = true ∧
    scan (step policy manager) start
      (posted start.ledger (history p ++ [.invoke pay])) = none := by
  refine ⟨rfl,?_⟩
  rw [PostedHistory.append,(replay p).2,PostedHistory.scan_append,(replay p).1]
  have last : posted paid.ledger ([.invoke pay] : List (Step p 3)) = [batch pay] := rfl
  rw [last]
  simp only [Option.bind_some,scan,settlement.2.1,Option.bind_none]

end SoraSwap.AuctionPostedExamples
