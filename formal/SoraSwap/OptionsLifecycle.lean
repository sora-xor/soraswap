/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsPurchase
import SoraSwap.OptionsExercise

/-!
Compose the two verified entry and settlement projections on the same ticket.
Cash operations on any series may be interleaved, including attempts to reuse
the key. The oracle log and fixed terms refer to this round. We assume the
correct strike, replay floor, oracle log, ticket and series are supplied.
-/
namespace SoraSwap.OptionsLifecycle
open OptionsCustody OptionsCustody.Projection
variable {n m p : Nat} {c : Config n} {key : Fin p} {i : Fin m}
  {f g : Factory n m p} {pos : Ticket n m} {writer : Fin n} {auth : Ledger.Admit n}
  {who : Fin n} {input : Call (n := n) m p}

theorem open_balance (book : Exact f.book) (seen : f.book.positions key = some pos)
    (live : pos.closed = false) : 0 < (f.book.seats pos.series).notional := by
  have h := delta f.book.positions key none (value (openAt pos.series))
  rw [book.openSum, seen] at h
  have positive := book.positive key pos seen
  simp only [value, Option.map_some, Option.getD_some, openAt, live, and_self,
    ite_true, Option.map_none, Option.getD_none] at h
  omega

def Closed (f : Factory n m p) (key : Fin p) :=
  ∃ x, f.book.positions key = some x ∧ x.closed = true

/-- An occupied key cannot disappear, change hands or change its lock
    while open. The only other outcome is a terminal record. -/
theorem occupied (seen : f.book.positions key = some pos)
    (ok : execute c auth f who input = some g) :
    g.book.positions key = some pos ∨ Closed g key := by
  obtain ⟨leg, h, _, book⟩ := unpack ok
  unfold Closed
  rw [book]
  cases input with
  | fund | withdraw | refund | surplus =>
    all_goals simp only [prepare] at h; split at h <;> cases h; exact Or.inl seen
  | buy _ j =>
    simp only [prepare] at h
    split at h
    · rename_i cond
      cases h
      have away : key ≠ j := by intro eq; subst j; simp [cond.1] at seen
      exact Or.inl (by simp [put, away, seen])
    · contradiction
  | close j =>
    rw [prepare] at h
    obtain ⟨x, _, r⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at r
    split at r
    · cases r
      by_cases same : key = j
      · exact Or.inr (by simp [same, put])
      · exact Or.inl (by simp [put, same, seen])
    · contradiction

theorem locked {swept : Nat} (safe : Sound c f) (seen : f.book.positions key = some pos)
    (live : pos.closed = false) (seat : (f.book.seats pos.series).writer = some writer)
    (calls : History c f g swept) :
    (g.book.positions key = some pos ∧ (g.book.seats pos.series).writer = some writer) ∨
    Closed g key := by
  induction calls with
  | start => exact .inl ⟨seen, seat⟩
  | rejected _ _ _ _ deny ih => simpa [applyCall, deny] using ih
  | accepted before _ _ _ step ih =>
    obtain ⟨backed, _, terminalKeys, _⟩ := preserves (accounting safe before).1 step
    rcases ih with ⟨prior, same⟩ | ⟨done, old, paid⟩
    · rcases occupied prior step with here | closed
      · exact .inl ⟨here, continuing_writer same step (open_balance backed.exact here live)⟩
      · exact .inr closed
    · exact .inr ⟨done, terminalKeys _ _ old paid, paid⟩

open OptionsExercise OptionsExercise.Projection

def terms (s : OptionsPurchase.Projection.Series) (strike : Nat) : Terms :=
  ⟨if s.kind = 1 then .shout else .outperformance, s.expiry, strike, s.multiplier, s.tick⟩

variable {s : OptionsPurchase.Projection.Series} {entry : OptionsPurchase.Projection.Context}
  {afterBuy beforeClose : Factory n m p} {expected notional strike swept : Nat}
  {closeAuth : Ledger.Admit n} {active : Bool} {actor : Context n} {route : Route}
  {previous : Int} {log : Log n} {row : Row}

theorem binds_terms
    (bought : OptionsPurchase.Projection.purchase c auth f who i key entry s expected notional =
      some (afterBuy, active)) :
    let t := terms s strike
    t.expiry = s.expiry ∧ t.multiplier = s.multiplier ∧ t.tick = s.tick ∧ t.strike = strike ∧
    ((expected = 1 ∧ t.kind = .shout) ∨ (expected = 2 ∧ t.kind = .outperformance)) := by
  obtain ⟨_, _, either, _, _, _, _, _, kind, _⟩ := OptionsPurchase.admitted bought
  rcases either with first | second <;> simp [terms, *]

/-- The two cash legs bind the same original buyer, premium and lock.
    Their balance equations are local to the two operations so intervening
    withdrawals, new purchases and unrelated settlements are allowed. -/
theorem lifecycle (safe : Sound c f) (tick : 0 < s.tick)
    (bought : OptionsPurchase.Projection.purchase c auth f who i key entry s expected notional =
      some (afterBuy, active))
    (calls : OptionsCustody.History c afterBuy beforeClose swept)
    (oracle : OptionsExercise.History (terms s strike) previous actor.now log row)
    (closed : exercise c closeAuth beforeClose key (terms s strike) actor row route = some g) :
    Sound c g ∧ g.ledger.supply = f.ledger.supply ∧ excess c g + swept = excess c f ∧
    ∃ writer packet,
      let premium := OptionsPurchase.Projection.premium s notional
      let lock := OptionsPurchase.Projection.collateral s notional
      let ticket : Ticket n m := ⟨who, i, notional, lock, premium, 0, false⟩
      let paid := min (price (terms s strike) notional (highest log) packet.data) lock
      beforeClose.book.positions key = some ticket ∧
      (f.book.seats i).writer = some writer ∧
      (beforeClose.book.seats i).writer = some writer ∧
      Rights (terms s strike) actor row ticket route packet ∧
      Published (terms s strike) previous actor.now log packet ∧
      paid ≤ lock ∧ s.tick ∣ paid ∧ s.tick ∣ lock - paid ∧
      afterBuy.ledger.balance c.asset who + premium = f.ledger.balance c.asset who ∧
      g.ledger.balance c.asset who = beforeClose.ledger.balance c.asset who + paid ∧
      (g.book.seats i).free + paid = (beforeClose.book.seats i).free + lock ∧
      g.book.positions key = some { ticket with closed := true, paid := paid, locked := 0 } := by
  obtain ⟨backed, supply, surplus, _, enough, fresh, _, _, debit⟩ :=
    OptionsPurchase.funded_purchase safe bought
  have call := (OptionsPurchase.purchase_iff.mp bought).2.1
  obtain ⟨_, positive, _, _, apart, _⟩ := purchased call
  have charge := (AssetRefunds.exact_payment (p := ⟨who, c.factory, c.asset,
    OptionsPurchase.Projection.premium s notional⟩) (auth := auth) apart debit).1
  have free : OptionsPurchase.Projection.collateral s notional ≤ (f.book.seats i).free := by
    obtain ⟨leg, h, _⟩ := unpack call
    simp only [prepare] at h
    split at h
    · rename_i gate
      exact gate.2.2.2.2.1
    · contradiction
  obtain ⟨w, initial⟩ := Option.isSome_iff_exists.mp
    (safe.exact.writer i (.inl (Nat.lt_of_lt_of_le positive (Nat.le_trans enough free))))
  have next := continuing_writer initial call (open_balance backed.exact fresh rfl)
  obtain ⟨middle, supply', _, diff⟩ := accounting backed calls
  obtain ⟨final, supply'', unchanged, pos, msg, found, rights, valid, payment⟩ :=
    settlement middle oracle closed
  rcases locked backed fresh rfl next calls with ⟨seen, same⟩ | ⟨done, seen, status⟩
  · have original := Option.some.inj (found.symm.trans seen)
    subst pos
    obtain ⟨ticket, budget, _, _, wallet⟩ := payment
    have precise := aligned (t := terms s strike) tick notional (highest log) msg.data
    refine ⟨final, supply''.trans (supply'.trans supply), by rw [unchanged, diff, surplus],
      w, msg, seen, initial, same, rights, valid, Nat.min_le_right _ _, precise.1, precise.2,
      charge, ?_, budget, ticket⟩
    split at wallet
    · rename_i zero
      rw [wallet, zero, Nat.add_zero]
    · exact (AssetRefunds.exact_payment (p := ⟨c.factory, who, c.asset, _⟩)
        (auth := closeAuth) apart.symm wallet.2).2.1
  · have eq := Option.some.inj (found.symm.trans seen)
    subst done
    simp [rights.2.1] at status

end SoraSwap.OptionsLifecycle
