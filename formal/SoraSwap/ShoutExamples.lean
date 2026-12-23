/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsPostedExamples
import SoraSwap.OptionsPrivacy

/-! Synthetic posted requests with a whole-unit settlement asset. The
writer deposits enough for a second transfer. The closed ticket must
therefore prevent replay even when the ledger alone would allow it. -/
namespace SoraSwap.ShoutExamples
open OptionsPostedExamples (base oracle unit)
open AssetPermitExamples (approve instantiate)
open PostedExamples (Item call allow selected)
open OptionsPosted (Round State Feed Route Ready step write)
open OptionsCustody.Projection (Ticket applyCall execute)
open OptionsExercise.Projection (Packet Row publish)
open PostedHistory (batch lookup posted scan)

set_option exponentiation.threshold 512
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def q := 20_000 * unit
def premium := 200 * unit
def round : Round :=
  ⟨⟨1,1,10,40_000 * unit,100,10_000,unit,⟨8000,6000,9500,1500⟩,false⟩,10_000,-1,-1,none⟩
def origin : Ledger.State 3 :=
  ⟨fun a => if a = 10 then .closed else .absent,
   fun a => if a = 10 then 50_000 * unit else 0,
   fun a i => if a = 10 ∧ i = 0 then 50_000 * unit else 0⟩
def opened : State 3 1 1 :=
  ⟨OptionsCustody.Projection.empty origin 1 1,1,1,fun _ => round⟩

def fund : Item :=
  ⟨approve "options.factory" "fund_series_collateral" Route.fund.signature.params
    [("series_id","7"),("amount","40000")]
    [.transfer (.fixed 10) .authority (.fixed 1) (.param "amount")],
   [⟨10,.transfer 0 1 (2 * q)⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def buy : Item :=
  ⟨approve "options.factory" "buy_shout" Route.buyShout.signature.params
    [("series_id","7"),("notional","20000")]
    [.transfer (.fixed 10) .authority (.fixed 1) (.quoted premium)],
   [⟨10,.transfer 0 1 premium⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def exercise : Item :=
  ⟨approve "options.factory" "exercise_shout_position" Route.shout.signature.params
    [("position_id","1")]
    [.transfer (.fixed 10) (.fixed 1) .authority (.quoted q)],
   [⟨10,.transfer 1 0 q⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def policy := PostedExamples.policy [fund,buy,exercise]
def pay := call exercise
def funded := write opened 2 (applyCall base.config allow opened.cash 0 (.fund 0 (2 * q)))
  (.fund 0 (2 * q))
def bought := write funded 2 (applyCall base.config allow funded.cash 0 (.buy 0 0 q premium q))
  (.buy 0 1 q)

theorem picked :
    lookup policy (batch (call fund)) = some fund.approval ∧
    lookup policy (batch (call buy)) = some buy.approval ∧
    lookup policy (batch pay) = some exercise.approval := by
  have distinct : (policy.approvals.map PostedExamples.method).Nodup := by decide +kernel
  exact ⟨selected distinct (.head _),selected distinct (.tail _ (.head _)),
    selected distinct (.tail _ (.tail _ (.head _)))⟩

theorem issued :
    step policy base opened (batch (call fund)) = some funded ∧
    step policy base funded (batch (call buy)) = some bought ∧
    step policy base bought (batch pay) = none := by
  simp only [step,picked.1,picked.2.1,picked.2.2,Option.bind_eq_bind,Option.bind_some]
  refine ⟨?_,rfl,rfl⟩
  have label : OptionsPosted.route (batch (call fund)).name = some .fund := OptionsPosted.named .fund
  have arg : OptionsPosted.read base policy.resolve fund.approval.ticket .fund =
      some (.fund 0 (2 * q)) := rfl
  have who : policy.resolve.account (policy.users fund.approval.ticket.key).account = some 0 := rfl
  rw [label,Option.bind_some,who,Option.bind_some,arg,Option.bind_some]
  rfl

def level : Int := 2 ^ 510 + 10_000
def mark : Packet := ⟨3,1,.mark level⟩
def row : Row := ⟨1,-1,none,some mark,level.toNat⟩
def feed : Feed 3 :=
  ⟨round.terms,-1,3,[(oracle,mark)],row,.update (.initial 3)
    (show publish round.terms oracle (OptionsExercise.Projection.start (-1)) mark = some row from rfl)⟩
def manager := {base with feed := fun _ => some feed, opening := 3, now := fun _ => 4}
def start := {bought with slot := 3}
def position : Ticket 3 1 := ⟨0,0,q,q,premium,0,false⟩
def paid := write start 4 (applyCall base.config allow start.cash 0 (.close 0 q))
  (.exercise 0 .shout)

theorem scaled : OptionsScale.Ready (fun _ => 0) manager.config start.cash := by
  have backed : Ledger.Backed origin := by
    intro a
    by_cases hit : a = 10
    · subst a; decide +kernel
    · simp [origin,hit]; rfl
  have safe : LedgerScale.Safe (fun _ => 0) origin := by
    refine ⟨backed,fun _ => by decide,?_,?_,?_⟩
    · intro a
      change 10 ^ 28 ∣ if a = 10 then 50_000 * unit else 0
      split <;> decide +kernel
    · intro a i
      change 10 ^ 28 ∣ if a = 10 ∧ i = 0 then 50_000 * unit else 0
      split <;> decide +kernel
    · intro a
      change (if a = 10 then 50_000 * unit else 0) < 2 ^ 511 * 10 ^ 28
      split <;> decide +kernel
  have first : execute base.config allow opened.cash 0 (.fund 0 (2 * q)) = some funded.cash := rfl
  have second : execute base.config allow funded.cash 0 (.buy 0 0 q premium q) = some bought.cash := rfl
  have initial : OptionsScale.Ready (fun _ => 0) base.config opened.cash :=
    OptionsScale.start safe base.config 1 1
  have deposit : OptionsScale.Inputs (fun _ => 0) base.config opened.cash.book (.fund 0 (2 * q)) := by
    unfold OptionsScale.Inputs
    decide +kernel
  have purchase : OptionsScale.Inputs (fun _ => 0) base.config funded.cash.book (.buy 0 0 q premium q) := by
    unfold OptionsScale.Inputs
    decide +kernel
  exact (OptionsScale.accepted (OptionsScale.accepted initial deposit first).1 purchase second).1

theorem ready : Ready manager start :=
  ⟨scaled.sound,Nat.le_refl 3⟩

theorem input :
    ShoutPosted.Input manager start exercise.approval.ticket 0 0 .shout position feed mark := by
  refine ⟨ready,by decide +kernel,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,
    by decide +kernel,?_,rfl⟩
  intro actor msg value mem shape
  change (actor,msg) ∈ [(oracle,mark)] at mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
  simp [mark] at shape
  subst value
  decide +kernel

theorem overflow :
    ShoutPayout.Projection.uncapped round.terms q row.floor level = none ∧
    ShoutPosted.payout start position feed mark = q ∧
    (OptionsPosted.plan manager start exercise.approval.ticket 0 (.exercise 0 .shout)).isSome = true := by
  have fits : Outperformance.Projection.Fits q := ⟨20_000,0,by decide,by decide,rfl⟩
  have full := ShoutPosted.saturated (level := level) input fits (.inl rfl) (by decide +kernel)
  exact ⟨by decide +kernel,full.1,full.2.2⟩

theorem covered :
    OptionsScale.Ready (fun _ => 0) manager.config paid.cash ∧
    Ledger.run (LedgerScale.checked (fun _ => 0) allow) start.ledger pay.inv.ops = some paid.ledger ∧
    Outperformance.Projection.Fits (position.locked - ShoutPosted.payout start position feed mark) := by
  have close : execute base.config allow start.cash 0 (.close 0 q) = some paid.cash := rfl
  have args : OptionsScale.Inputs (fun _ => 0) manager.config start.cash.book (.close 0 q) := by
    unfold OptionsScale.Inputs
    decide +kernel
  exact ⟨(OptionsScale.accepted scaled args close).1,rfl,(OptionsScale.shout input scaled rfl).2.2⟩

theorem settlement :
    step policy manager start (batch pay) = some paid ∧
    step policy manager paid (batch pay) = none := by
  simp only [step,picked.2.2,Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl⟩

theorem balances :
    start.cash.book.reserved = q ∧ start.cash.book.premiums = premium ∧
    paid.cash.book.positions 0 = some {position with locked := 0,paid := q,closed := true} ∧
    paid.cash.book.reserved = 0 ∧ paid.cash.book.settled = q ∧ paid.cash.book.free = 20_200 * unit ∧
    paid.ledger.balance 10 0 = 29_800 * unit ∧ paid.ledger.balance 10 1 = 20_200 * unit := by
  decide +kernel

theorem checked (pop : SignerTimeline.Population) :
    OptionsPosted.Checked policy manager start ([.invoke pay] : List (MultiSigner.Step pop 3)) paid := by
  apply OptionsPosted.verified ready
  have one : posted start.ledger ([.invoke pay] : List (MultiSigner.Step pop 3)) = [batch pay] := rfl
  simp only [one,scan,settlement.1,Option.bind_some]

theorem replay (pop : SignerTimeline.Population) :
    (Ledger.run allow paid.ledger pay.inv.ops).isSome = true ∧
    scan (step policy manager) start
      (posted start.ledger ([.invoke pay,.invoke pay] : List (MultiSigner.Step pop 3))) = none := by
  refine ⟨rfl,?_⟩
  have both : posted start.ledger ([.invoke pay,.invoke pay] : List (MultiSigner.Step pop 3)) =
      [batch pay,batch pay] := rfl
  simp only [both,scan,settlement.1,settlement.2,Option.bind_some,Option.bind_none]

/-- The product side of the combined check accepts the payments in this
    example, rejects replay, and enforces both lifetime purchase budgets.
    The two altered totals below are arithmetic probes, not histories. -/
theorem budgets :
    let sc : Ledger.Asset → Nat := fun _ => 0
    let n := 2 ^ 511 * unit
    let b := funded.cash.book
    let withBook := fun (book : OptionsCustody.Projection.Book 3 1 1) =>
      {funded with cash := {funded.cash with book := book}}
    OptionsPrivacy.step sc base policy opened (batch (call fund)) = some funded ∧
    OptionsPrivacy.step sc base policy funded (batch (call buy)) = some bought ∧
    OptionsPrivacy.step sc manager policy start (batch pay) = some paid ∧
    OptionsPrivacy.step sc manager policy paid (batch pay) = none ∧
    OptionsPrivacy.budget sc base policy (withBook {b with premiums := n - premium}) (batch (call buy)) = false ∧
    OptionsPrivacy.budget sc base policy (withBook {b with settled := n - q}) (batch (call buy)) = false := by
  intro sc n b withBook
  have fundRoute : OptionsPosted.route (batch (call fund)).name = some .fund := OptionsPosted.named .fund
  have buyRoute : OptionsPosted.route (batch (call buy)).name = some .buyShout := OptionsPosted.named .buyShout
  have cash : OptionsPosted.read base policy.resolve fund.approval.ticket .fund =
      some (.fund 0 (2 * q)) := rfl
  have amount : OptionsPosted.read base policy.resolve buy.approval.ticket .buyShout =
      some (.buy 0 1 q) := rfl
  have deposit : OptionsPrivacy.budget sc base policy opened (batch (call fund)) = true := by
    rw [OptionsPrivacy.budget,picked.1,Option.bind_some,fundRoute,Option.bind_some,cash]
    decide +kernel
  have purchase : OptionsPrivacy.budget sc base policy funded (batch (call buy)) = true := by
    rw [OptionsPrivacy.budget,picked.2.1,Option.bind_some,buyRoute,Option.bind_some,amount]
    decide +kernel
  have ok : OptionsPrivacy.budget sc manager policy start (batch pay) = true := by
    rw [OptionsPrivacy.budget,picked.2.2]; rfl
  refine ⟨by rw [OptionsPrivacy.step,ite_eq_left deposit,issued.1],
    by rw [OptionsPrivacy.step,ite_eq_left purchase,issued.2.1],
    by rw [OptionsPrivacy.step,ite_eq_left ok,settlement.1],
    by simp only [OptionsPrivacy.step,settlement.2,ite_self],?_,?_⟩
  all_goals
    rw [OptionsPrivacy.budget,picked.2.1,Option.bind_some,buyRoute,Option.bind_some,amount]
    decide +kernel

end SoraSwap.ShoutExamples
