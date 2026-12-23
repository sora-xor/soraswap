/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsLifecycle
import SoraSwap.ShoutPayout

/-!
Dispatch both option kinds to checked arithmetic. The outperformance
proof follows the funded ticket through intervening custody operations.
ShoutSettlement covers the other kind. Asset scale and round terms stay
fixed through closure. Cumulative book and ledger arithmetic must fit.
-/
namespace SoraSwap.OptionsSettlement

open OptionsCustody OptionsCustody.Projection OptionsExercise OptionsExercise.Projection
open OptionsLifecycle (terms)
open Outperformance.Projection (Fits checked)
set_option exponentiation.threshold 512

variable {n m p : Nat} {c : Config n} {auth : Ledger.Admit n} {key : Fin p}
  {f g afterBuy : Factory n m p} {who : Fin n} {pos : Ticket n m}

/-- The desired amount is used only through the minimum in close_position.
    This equality includes all book updates and either ledger outcome. -/
theorem capped_close (seen : f.book.positions key = some pos) (desired : Nat) :
    execute c auth f who (.close key (min desired pos.locked)) =
      execute c auth f who (.close key desired) := by
  simp only [execute, prepare, seen, Option.bind_some, Nat.min_assoc, Nat.min_self]

namespace Projection

def desired (t : Terms) (pos : Ticket n m) (floor : Nat) : Data → Option Nat
  | .final (.outperformance _ _ base quote) => checked t pos.notional pos.locked base quote
  | .mark level | .final (.shout level) =>
    ShoutPayout.Projection.checked t pos.notional pos.locked floor level

def settle (c : Config n) (auth : Ledger.Admit n) (f : Factory n m p) (key : Fin p)
    (t : Terms) (ctx : Context n) (s : Row) (route : Route) :=
  (f.book.positions key).bind fun pos =>
    (select t ctx s pos route).bind fun packet =>
      (desired t pos s.floor packet.data).bind fun amount =>
        execute c auth f ctx.actor (.close key amount)

end Projection
open Projection

variable {series : OptionsPurchase.Projection.Series} {entry : OptionsPurchase.Projection.Context}
  {i : Fin m} {q strike swept : Nat} {ctx : Context n}
  {active : Bool} {previous : Int} {log : Log n} {s : Row}

/-- A successful buy fixes the lock for as long as the key can still be
    exercised. An arithmetic failure after selection requires the final
    capped payment itself to be unrepresentable. -/
theorem after_purchase (safe : Sound c f)
    (buy : OptionsPurchase.Projection.purchase c auth f who i key entry series 2 q =
      some (afterBuy, active))
    (history : OptionsCustody.History c afterBuy g swept)
    (oracle : OptionsExercise.History (terms series strike) previous ctx.now log s)
    (fits : Fits (OptionsPurchase.Projection.collateral series q))
    (positive : 0 < series.tick) (tick : series.tick ≤ 10 ^ 28)
    (rate : series.multiplier < 2 ^ 511) (route : Route) (grant : Ledger.Admit n) :
    let t := terms series strike
    let result := settle c grant g key t ctx s route
    result = exercise c grant g key t ctx s route ∨
      (result = none ∧ ∃ ticket packet mark quoteMark base quote,
        g.book.positions key = some ticket ∧ select t ctx s ticket route = some packet ∧
        packet.data = .final (.outperformance mark quoteMark base quote) ∧
        ¬Fits (Outperformance.Projection.payout t q
          (OptionsPurchase.Projection.collateral series q) base quote)) := by
  intro t result
  have kind : (terms series strike).kind = .outperformance := by
    rcases (OptionsLifecycle.binds_terms (strike := strike) buy).2.2.2.2 with a | b
    · cases a.1
    · exact b.2
  obtain ⟨backed, _, _, _, _, seen, _⟩ := OptionsPurchase.funded_purchase safe buy
  have live := OptionsLifecycle.open_balance backed.exact seen rfl
  obtain ⟨w, seat⟩ := Option.isSome_iff_exists.mp (backed.exact.writer i (.inr live))
  rcases OptionsLifecycle.locked backed seen rfl seat history with
    ⟨here, _⟩ | ⟨done, here, closed⟩
  · let ticket : Ticket n m := ⟨who, i, q, OptionsPurchase.Projection.collateral series q,
        OptionsPurchase.Projection.premium series q, 0, false⟩
    change g.book.positions key = some ticket at here
    simp only [result, settle, exercise, here, Option.bind_some]
    cases choice : select t ctx s ticket route with
    | none => exact Or.inl rfl
    | some packet =>
      obtain ⟨_, actor, _, accepted⟩ := authorized oracle choice
      simp only [Option.bind_some]
      cases data : packet.data with
      | mark =>
        simp [Accepted, data, kind] at accepted
      | final outcome =>
        cases outcome with
        | shout =>
          simp [Accepted, data, valid, kind] at accepted
        | outperformance mark quoteMark base quote =>
          unfold Accepted at accepted
          rw [data] at accepted
          obtain ⟨_, _, _, _, _, _, _, _, validResult, _⟩ := accepted
          have funded : ticket.locked = OptionsPurchase.Projection.amount q t.multiplier t.tick := rfl
          have evaluated := Outperformance.evaluated (q := q) (t := t) validResult
            funded fits positive tick rate
          simp only [desired, show ticket.notional = q from rfl, evaluated,
            Outperformance.capped (t := t) (q := q) funded s.floor mark quoteMark,
            Outperformance.Projection.store]
          split
          · exact Or.inl (capped_close here _)
          · rename_i failed
            refine Or.inr ⟨rfl, ticket, packet, mark, quoteMark, base, quote,
              rfl, choice, data, ?_⟩
            rw [Outperformance.capped (locked := OptionsPurchase.Projection.collateral series q)
              (q := q) (t := t) rfl s.floor mark quoteMark]
            exact fun h => failed (Outperformance.stores_iff.mpr h)
  · left
    simp [result, exercise, settle, here, select, closed]

/-- A sufficient storage bound yields exact equality for every route,
    including rejected calls, completed tickets and denied transfers. -/
theorem exact_of_capacity {scale : Nat} (safe : Sound c f)
    (buy : OptionsPurchase.Projection.purchase c auth f who i key entry series 2 q =
      some (afterBuy, active))
    (history : OptionsCustody.History c afterBuy g swept)
    (oracle : OptionsExercise.History (terms series strike) previous ctx.now log s)
    (fits : Fits (OptionsPurchase.Projection.collateral series q))
    (digits : scale ≤ 28) (tick : series.tick = 10 ^ (28 - scale))
    (capacity : OptionsPurchase.Projection.collateral series q / series.tick < 2 ^ 511)
    (rate : series.multiplier < 2 ^ 511) (route : Route) (grant : Ledger.Admit n) :
    settle c grant g key (terms series strike) ctx s route =
      exercise c grant g key (terms series strike) ctx s route := by
  have positive : 0 < series.tick := by rw [tick]; exact Nat.pow_pos (by decide)
  have bound : series.tick ≤ 10 ^ 28 := by
    rw [tick]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  rcases after_purchase safe buy history oracle fits positive bound rate route grant with
    ok | ⟨_, _, _, _, _, base, quote, _, _, _, failed⟩
  · exact ok
  · exact False.elim (failed (Outperformance.result_fits (t := terms series strike)
      (q := q) rfl digits tick capacity base quote).1)

/-- Even outside the sufficient storage range, every successful checked
    close pays the original buyer the capped reference price and releases
    exactly the unused remainder to the same series. -/
theorem paid {next : Factory n m p} {route : Route} {grant : Ledger.Admit n}
    (safe : Sound c f)
    (buy : OptionsPurchase.Projection.purchase c auth f who i key entry series 2 q =
      some (afterBuy, active))
    (history : OptionsCustody.History c afterBuy g swept)
    (oracle : OptionsExercise.History (terms series strike) previous ctx.now log s)
    (fits : Fits (OptionsPurchase.Projection.collateral series q))
    (positive : 0 < series.tick) (tick : series.tick ≤ 10 ^ 28)
    (rate : series.multiplier < 2 ^ 511)
    (ok : settle c grant g key (terms series strike) ctx s route = some next) :
    Sound c next ∧ next.ledger.supply = f.ledger.supply ∧
    excess c next + swept = excess c f ∧
    ∃ packet, Published (terms series strike) previous ctx.now log packet ∧
      let lock := OptionsPurchase.Projection.collateral series q
      let amount := min (price (terms series strike) q (highest log) packet.data) lock
      next.ledger.balance c.asset who = g.ledger.balance c.asset who + amount ∧
      (next.book.seats i).free + amount = (g.book.seats i).free + lock := by
  have success : exercise c grant g key (terms series strike) ctx s route = some next := by
    rcases after_purchase safe buy history oracle fits positive tick rate route grant with
      eq | ⟨deny, _⟩
    · exact eq.symm.trans ok
    · simp [ok] at deny
  obtain ⟨sound, supply, surplus, _, packet, _, _, _, _, published, _, _, _, _, amount, free, _⟩ :=
    OptionsLifecycle.lifecycle safe positive buy history oracle success
  exact ⟨sound, supply, surplus, packet, published, amount, free⟩

end SoraSwap.OptionsSettlement
