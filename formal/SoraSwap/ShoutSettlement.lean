/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsSettlement

/-! Both ways of closing a purchased shout ticket. The strike, settlement
scale and round terms stay fixed. The packet log contains accepted native
integer marks. Cumulative bookkeeping and ledger arithmetic must fit. -/
namespace SoraSwap.ShoutSettlement

open OptionsCustody OptionsCustody.Projection OptionsExercise OptionsExercise.Projection
open OptionsLifecycle (terms)
open OptionsPurchase.Projection (Series collateral premium)
open OptionsSettlement.Projection (settle desired)
open Outperformance.Projection (Fits stores store)
set_option exponentiation.threshold 512

variable {n m p : Nat} {c : Config n} {auth grant : Ledger.Admit n} {key : Fin p}
  {f g afterBuy next : Factory n m p} {who : Fin n} {pos : Ticket n m}
  {series : Series} {entry : OptionsPurchase.Projection.Context} {i : Fin m}
  {q strike swept : Nat} {ctx : Context n} {active : Bool} {previous : Int}
  {log : Log n} {s : Row} {route : Route} {packet : Packet} {t : Terms}

/-- No price cap on the oracle. Each mark fits the positive part of
    the host signed integer range. -/
def NativeMarks (xs : Log n) :=
  ∀ actor msg level, (actor, msg) ∈ xs →
    (msg.data = .mark level ∨ msg.data = .final (.shout level)) → level.toNat < 2 ^ 511

theorem peak (marks : NativeMarks log) : highest log < 2 ^ 511 := by
  have le : highest log ≤ 2 ^ 511 - 1 := by
    apply (highest_le_iff _ _).mpr
    intro actor msg level mem shape
    exact Nat.le_sub_one_of_lt (marks actor msg level mem (.inl shape))
  omega

theorem selected (oracle : OptionsExercise.History t previous ctx.now log s)
    (kind : t.kind = .shout) (choice : select t ctx s pos route = some packet)
    (marks : NativeMarks log) :
    ∃ level, (packet.data = .mark level ∨ packet.data = .final (.shout level)) ∧
      0 ≤ level ∧ level.toNat < 2 ^ 511 := by
  obtain ⟨_,actor,mem,ok⟩ := authorized oracle choice
  cases data : packet.data with
  | mark level =>
    refine ⟨level,.inl rfl,?_,marks actor packet level mem (.inl data)⟩
    simp [Accepted,data,kind] at ok
    exact ok.2.2.2.2.2.2.2.2
  | final outcome =>
    cases outcome with
    | outperformance => simp [Accepted,data,valid,kind] at ok
    | shout level =>
      refine ⟨level,.inr rfl,?_,marks actor packet level mem (.inr data)⟩
      simp [Accepted,data,valid,kind] at ok
      exact ok.2.2.2.2.2.2.2.2.1

theorem quote (oracle : OptionsExercise.History t previous ctx.now log s)
    (kind : t.kind = .shout) (choice : select t ctx s pos route = some packet)
    (marks : NativeMarks log) (strikeFits : t.strike < 2 ^ 511)
    (funded : pos.locked = OptionsPurchase.Projection.amount pos.notional t.multiplier t.tick)
    (fits : Fits pos.locked) :
    desired t pos s.floor packet.data =
      store (min (price t pos.notional (highest log) packet.data) pos.locked) := by
  obtain ⟨level,shape,_,mark⟩ := selected oracle kind choice marks
  have eq := ShoutPayout.evaluated funded fits strikeFits (peak marks) mark
  rw [(evidence oracle).peak]
  rcases shape with data | data <;> rw [data] <;> exact eq

/-- The selection, authorization and ledger decisions are the original
    ones. Only the final capped amount can fail the numeric storage test. -/
theorem close (seen : g.book.positions key = some pos)
    (oracle : OptionsExercise.History t previous ctx.now log s)
    (kind : t.kind = .shout) (choice : select t ctx s pos route = some packet)
    (marks : NativeMarks log) (strikeFits : t.strike < 2 ^ 511)
    (funded : pos.locked = OptionsPurchase.Projection.amount pos.notional t.multiplier t.tick)
    (fits : Fits pos.locked) :
    let amount := min (price t pos.notional (highest log) packet.data) pos.locked
    settle c grant g key t ctx s route =
      if stores (amount,28) then exercise c grant g key t ctx s route else none := by
  intro amount
  simp only [settle,exercise,seen,Option.bind_some,choice]
  rw [quote oracle kind choice marks strikeFits funded fits,(evidence oracle).peak,store]
  unfold amount
  split
  · exact OptionsSettlement.capped_close seen _
  · rfl

/-- Intervening calls can spend other funds and settle other positions.
    The original lock survives at this key until it is closed. -/
theorem after_purchase (safe : Sound c f)
    (buy : OptionsPurchase.Projection.purchase c auth f who i key entry series 1 q =
      some (afterBuy,active))
    (history : OptionsCustody.History c afterBuy g swept)
    (oracle : OptionsExercise.History (terms series strike) previous ctx.now log s)
    (marks : NativeMarks log) (strikeFits : strike < 2 ^ 511)
    (fits : Fits (collateral series q)) (route : Route) (grant : Ledger.Admit n) :
    let t := terms series strike
    let result := settle c grant g key t ctx s route
    result = exercise c grant g key t ctx s route ∨
      (result = none ∧ ∃ ticket packet level,
        g.book.positions key = some ticket ∧ select t ctx s ticket route = some packet ∧
        (packet.data = .mark level ∨ packet.data = .final (.shout level)) ∧
        ¬ Fits (ShoutPayout.Projection.payout t q (collateral series q) (highest log) level)) := by
  intro t result
  have kind : t.kind = .shout := by
    rcases (OptionsLifecycle.binds_terms (strike := strike) buy).2.2.2.2 with a | b
    · exact a.2
    · cases b.1
  obtain ⟨backed,_,_,_,_,seen,_⟩ := OptionsPurchase.funded_purchase safe buy
  have live := OptionsLifecycle.open_balance backed.exact seen rfl
  obtain ⟨w,seat⟩ := Option.isSome_iff_exists.mp (backed.exact.writer i (.inr live))
  rcases OptionsLifecycle.locked backed seen rfl seat history with ⟨here,_⟩ | ⟨done,here,closed⟩
  · let ticket : Ticket n m := ⟨who,i,q,collateral series q,premium series q,0,false⟩
    change g.book.positions key = some ticket at here
    cases choice : select t ctx s ticket route with
    | none =>
      left
      simp only [result,settle,exercise,here,Option.bind_some,choice,Option.bind_none]
    | some msg =>
      have eq := close (c := c) (grant := grant) here oracle kind choice marks strikeFits rfl fits
      obtain ⟨level,shape,_,_⟩ := selected oracle kind choice marks
      dsimp only at eq
      split at eq
      · exact .inl eq
      · rename_i fail
        refine .inr ⟨eq,ticket,msg,level,here,choice,shape,?_⟩
        intro fitsPay
        apply fail
        rcases shape with data | data <;> rw [data] <;> exact Outperformance.stores_iff.mpr fitsPay
  · left
    simp [result,settle,exercise,here,select,closed]

theorem exact_of_capacity {scale : Nat} (safe : Sound c f)
    (buy : OptionsPurchase.Projection.purchase c auth f who i key entry series 1 q =
      some (afterBuy,active))
    (history : OptionsCustody.History c afterBuy g swept)
    (oracle : OptionsExercise.History (terms series strike) previous ctx.now log s)
    (marks : NativeMarks log) (strikeFits : strike < 2 ^ 511)
    (fits : Fits (collateral series q)) (digits : scale ≤ 28)
    (tick : series.tick = 10 ^ (28 - scale))
    (capacity : collateral series q / series.tick < 2 ^ 511)
    (route : Route) (grant : Ledger.Admit n) :
    settle c grant g key (terms series strike) ctx s route =
      exercise c grant g key (terms series strike) ctx s route := by
  rcases after_purchase safe buy history oracle marks strikeFits fits route grant with
    ok | ⟨_,_,_,level,_,_,_,failed⟩
  · exact ok
  · exact False.elim (failed (ShoutPayout.result_fits (t := terms series strike) (q := q)
      (floor := highest log) (level := level) rfl digits tick capacity).1)

/-- A successful early or expiry payment goes to the original buyer,
    closes the ticket and returns the remainder to the same writer. -/
theorem paid (safe : Sound c f)
    (buy : OptionsPurchase.Projection.purchase c auth f who i key entry series 1 q =
      some (afterBuy,active))
    (history : OptionsCustody.History c afterBuy g swept)
    (oracle : OptionsExercise.History (terms series strike) previous ctx.now log s)
    (marks : NativeMarks log) (strikeFits : strike < 2 ^ 511)
    (fits : Fits (collateral series q)) (positive : 0 < series.tick)
    (ok : settle c grant g key (terms series strike) ctx s route = some next) :
    Sound c next ∧ next.ledger.supply = f.ledger.supply ∧ excess c next + swept = excess c f ∧
    ∃ writer packet,
      let lock := collateral series q
      let ticket : Ticket n m := ⟨who,i,q,lock,premium series q,0,false⟩
      let amount := min (price (terms series strike) q (highest log) packet.data) lock
      (f.book.seats i).writer = some writer ∧ (g.book.seats i).writer = some writer ∧
      Rights (terms series strike) ctx s ticket route packet ∧
      Published (terms series strike) previous ctx.now log packet ∧
      amount ≤ lock ∧ series.tick ∣ amount ∧ series.tick ∣ lock - amount ∧
      afterBuy.ledger.balance c.asset who + premium series q = f.ledger.balance c.asset who ∧
      next.ledger.balance c.asset who = g.ledger.balance c.asset who + amount ∧
      (next.book.seats i).free + amount = (g.book.seats i).free + lock ∧
      next.book.positions key = some {ticket with closed := true,paid := amount,locked := 0} := by
  have success : exercise c grant g key (terms series strike) ctx s route = some next := by
    rcases after_purchase safe buy history oracle marks strikeFits fits route grant with
      eq | ⟨deny,_⟩
    · exact eq.symm.trans ok
    · simp [ok] at deny
  obtain ⟨sound,supply,surplus,writer,msg,_,rest⟩ :=
    OptionsLifecycle.lifecycle safe positive buy history oracle success
  exact ⟨sound,supply,surplus,writer,msg,rest⟩

end SoraSwap.ShoutSettlement
