/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsPosted
import SoraSwap.ShoutSettlement

/-! Completeness of the posted shout plan for an already selected ticket.
The plan also checks that its desired amount closes at the reference price.
A successful plan still needs the posting, payment and ledger checks. -/
namespace SoraSwap.ShoutPosted
open OptionsPosted (Manager State Feed Ready Valid Current Applied History plan quoted context)
open OptionsCustody.Projection (Ticket)
open OptionsExercise (highest)
open OptionsExercise.Projection (Packet Route select price)
open OptionsPurchase.Projection (collateral)
open OptionsSettlement.Projection (desired)
open Outperformance.Projection (Fits store stores)
open ShoutSettlement (NativeMarks)

set_option exponentiation.threshold 512

variable {n m p : Nat}

structure Input (c : Manager n m p) (s : State n m p) (t : AssetIntent.Ticket)
    (actor : Fin n) (k : Fin p) (path : Route) (pos : Ticket n m) (f : Feed n) (msg : Packet) : Prop where
  ready : Ready c s
  clock : s.slot ≤ c.now t
  seen : s.cash.book.positions k = some pos
  feed : c.feed k = some f
  valid : Valid c (s.rounds pos.series)
  current : Current c (s.rounds pos.series) f
  kind : (s.rounds pos.series).terms.kind = .shout
  funded : pos.locked = collateral (s.rounds pos.series).series pos.notional
  strikeFits : (s.rounds pos.series).strike < 2 ^ 511
  marks : NativeMarks f.log
  choice : select (s.rounds pos.series).terms (context c t actor) f.row pos path = some msg

def payout (s : State n m p) (pos : Ticket n m) (f : Feed n) (msg : Packet) :=
  min (price (s.rounds pos.series).terms pos.notional (highest f.log) msg.data) pos.locked

variable {c : Manager n m p} {s v z : State n m p} {t : AssetIntent.Ticket}
  {actor : Fin n} {k : Fin p} {path : Route} {pos : Ticket n m} {f : Feed n} {msg : Packet}

theorem history (h : Input c s t actor k path pos f msg) :
    OptionsExercise.History (s.rounds pos.series).terms (s.rounds pos.series).previous
      (context c t actor).now f.log f.row := by
  rw [← h.current.2.1,← h.current.2.2.1]
  exact .later f.evidence (Nat.le_trans h.current.1 (Nat.le_trans h.ready.2 h.clock))

theorem quote (h : Input c s t actor k path pos f msg) (fits : Fits pos.locked) :
    desired (s.rounds pos.series).terms pos f.row.floor msg.data = store (payout s pos f msg) := by
  exact ShoutSettlement.quote (history h) h.kind h.choice h.marks h.strikeFits h.funded fits

/-- Derive the post-computation comparison from the oracle log and the
    stored lock. It is not an additional premise on the selected input. -/
theorem agreement {amount : Nat} (h : Input c s t actor k path pos f msg) (fits : Fits pos.locked)
    (ok : desired (s.rounds pos.series).terms pos f.row.floor msg.data = some amount) :
    min amount pos.locked = min (quoted (s.rounds pos.series) pos f msg) pos.locked := by
  rw [quote h fits,store] at ok
  split at ok
  · rw [← Option.some.inj ok,payout,quoted,(OptionsExercise.evidence (history h)).peak,
      Nat.min_assoc,Nat.min_self]
  · contradiction

private theorem attached {α β : Type} {o : Option α} {x : α}
    (eq : o = some x) (fn : {y // o = some y} → Option β) :
    o.attach.bind fn = fn ⟨x,eq⟩ := by
  subst o
  rfl

private theorem missing {α β : Type} {o : Option α}
    (eq : o = none) (fn : {y // o = some y} → Option β) :
    o.attach.bind fn = none := by
  subst o
  rfl

theorem evaluated (h : Input c s t actor k path pos f msg) (fits : Fits pos.locked) :
    (plan c s t actor (.exercise k path)).map Subtype.val =
      if stores (payout s pos f msg,28)
      then some (.close k (quoted (s.rounds pos.series) pos f msg)) else none := by
  have checked := quote h fits
  rw [store] at checked
  split
  · rename_i small
    rw [ite_eq_left small] at checked
    have guards := And.intro h.valid (And.intro h.current (And.intro h.funded (agreement h fits checked)))
    simp only [plan,Option.bind_eq_bind,attached h.seen,attached h.feed,attached h.choice,
      attached checked,dite_eq_left guards]
    rfl
  · rename_i large
    rw [ite_eq_right large] at checked
    simp only [plan,Option.bind_eq_bind,attached h.seen,attached h.feed,attached h.choice,
      missing checked]
    rfl

theorem exact (h : Input c s t actor k path pos f msg) (fits : Fits pos.locked) :
    (plan c s t actor (.exercise k path)).isSome = true ↔
      Fits (min (price (s.rounds pos.series).terms pos.notional (highest f.log) msg.data) pos.locked) := by
  have eq := congrArg Option.isSome (evaluated h fits)
  rw [Option.isSome_map] at eq
  rw [eq]
  change _ ↔ Fits (payout s pos f msg)
  simp [Fits,← Outperformance.stores_iff]

/-- At asset precision, a lock with a bounded tick count leaves enough
    room for the payment and the balance returned to the writer. -/
theorem capacity (h : Input c s t actor k path pos f msg)
    (bound : pos.locked / (s.rounds pos.series).terms.tick < 2 ^ 511) :
    (plan c s t actor (.exercise k path)).isSome = true ∧
    Fits (payout s pos f msg) ∧ Fits (pos.locked - payout s pos f msg) := by
  let w := s.rounds pos.series
  have digits : c.scale.val ≤ 28 := Nat.le_of_lt_succ c.scale.isLt
  have tick : w.terms.tick = 10 ^ (28 - c.scale.val) := h.valid.2.1
  have fits : Fits pos.locked := by
    apply LedgerScale.AtScale.fits (scale := c.scale.val)
    refine ⟨digits,pos.locked / w.terms.tick,bound,?_⟩
    have base : 10 ^ 28 = w.terms.tick * 10 ^ c.scale.val := by
      rw [tick,← Nat.pow_add,Nat.sub_add_cancel digits]
    have aligned : w.terms.tick ∣ pos.locked := by
      rw [h.funded]
      exact Nat.dvd_mul_left ..
    rw [base,← Nat.mul_assoc,Nat.div_mul_cancel aligned]
  obtain ⟨level,shape,_,_⟩ := ShoutSettlement.selected (history h) h.kind h.choice h.marks
  have numeric := ShoutPayout.result_fits (t := w.terms) (q := pos.notional)
    (floor := highest f.log) (level := level) h.funded digits tick bound
  have both : Fits (payout s pos f msg) ∧ Fits (pos.locked - payout s pos f msg) := by
    unfold payout
    rcases shape with data | data <;> rw [data] <;> exact numeric
  exact ⟨(exact h fits).mpr both.1,both⟩

/-- Once the intrinsic rate reaches the funding multiplier, even a
    reference quote outside the mantissa range gives a full-lock plan. -/
theorem saturated {level : Int} (h : Input c s t actor k path pos f msg) (fits : Fits pos.locked)
    (shape : msg.data = .mark level ∨ msg.data = .final (.shout level))
    (above : (s.rounds pos.series).terms.multiplier ≤
      max (highest f.log) level.toNat - (s.rounds pos.series).terms.strike) :
    payout s pos f msg = pos.locked ∧
    desired (s.rounds pos.series).terms pos f.row.floor msg.data = some pos.locked ∧
    (plan c s t actor (.exercise k path)).isSome = true := by
  let w := s.rounds pos.series
  have high : pos.locked ≤ price w.terms pos.notional (highest f.log) (.mark level) := by
    rw [h.funded]
    exact Nat.mul_le_mul_right _ (Nat.div_le_div_right (Nat.mul_le_mul_left _ above))
  have full : payout s pos f msg = pos.locked := by
    unfold payout
    rcases shape with data | data <;> rw [data] <;> exact Nat.min_eq_right high
  refine ⟨full,?_,(exact h fits).mpr ?_⟩
  · rw [quote h fits,full,store,ite_eq_left (Outperformance.stores_iff.mpr fits)]
  · change Fits (payout s pos f msg)
    rw [full]
    exact fits

/-- A posted exercise consumes the key. Any later attempt fails already
    at planning, independently of the new caller, route and mark. -/
theorem no_replay {d : PostedHistory.Policy n} {x : MultiSigner.Call n}
    {a : AssetPermit.Approval n} {r : OptionsPosted.Route}
    (app : Applied d c s x v a r actor (.exercise k path))
    (safe : Ready c s) (later : History c v z)
    (next : AssetIntent.Ticket) (who : Fin n) (route : Route) :
    plan c z next who (.exercise k route) = none := by
  obtain ⟨_,selected,ok,_⟩ := app.selected
  cases selected
  obtain ⟨_,_,_,closed,_⟩ := OptionsCustody.payout ok
  obtain ⟨_,calls⟩ := later.custody
  have persists := (OptionsCustody.accounting (OptionsCustody.preserves safe.1 ok).1 calls).2.2.1
    k _ closed rfl
  cases plan c z next who (.exercise k route) with
  | none => rfl
  | some result =>
    obtain ⟨_,proof⟩ := result
    cases proof with
    | exercise seen _ _ _ _ pick _ _ =>
      cases Option.some.inj (persists.symm.trans seen)
      simp [select] at pick

end SoraSwap.ShoutPosted
