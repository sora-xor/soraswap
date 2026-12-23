/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsCustody

/-!
Oracle and exercise projection for one purchased ticket of a series round.
Start with a fresh ticket and the series replay floor saved across sync.
Assume faithful series and ticket lookup, fixed terms through closure,
monotone block heights, authenticated caller and roles, and the current
configured authority and tolerance at each invocation. A lifecycle visit
models the selected series only. Decimal marks are signed scaled integers.
Assume representable intermediate arithmetic and a positive settlement
tick in 10⁻²⁸ units. A positive attestation hash is the contract's check.
-/
namespace SoraSwap.OptionsExercise
open OptionsCustody OptionsCustody.Projection
variable {n m p : Nat}

namespace Projection

inductive Kind
  | shout | outperformance
  deriving DecidableEq

structure Terms where
  kind : Kind
  expiry : Nat
  strike : Nat
  multiplier : Nat
  tick : Nat

structure Context (n : Nat) where
  actor : Fin n
  oracle : Fin n
  entry : Bool
  assetOps : Bool
  now : Nat
  stale : Nat

inductive Final where
  | shout (level : Int)
  | outperformance (mark quoteMark base quote : Int)

inductive Data where
  | mark (level : Int)
  | final (result : Final)

structure Packet where
  slot : Int
  hash : Int
  data : Data

structure Row where
  status : Nat
  seriesSlot : Int
  result : Option Packet
  last : Option Packet
  floor : Nat

def start (previous : Int) : Row := ⟨1, previous, none, none, 0⟩

def visit (t : Terms) (now : Nat) (s : Row) :=
  if s.status = 1 ∧ now ≥ t.expiry then { s with status := 2 } else s

def fresh (ctx : Context n) (slot : Int) :=
  decide (slot ≥ 0 ∧ ctx.now ≥ slot ∧ (ctx.now : Int) - slot ≤ ctx.stale)

def valid (t : Terms) : Final → Bool
  | .shout level => decide (t.kind = .shout ∧ level ≥ 0)
  | .outperformance mark quoteMark base quote =>
    decide (t.kind = .outperformance ∧ mark ≥ 0 ∧ quoteMark ≥ 0 ∧
      base ≥ -1000000 ∧ base ≤ 1000000 ∧ quote ≥ -1000000 ∧ quote ≤ 1000000)

def lastSlot (s : Row) := (s.last.map Packet.slot).getD (-1)

def publish (t : Terms) (ctx : Context n) (s : Row) (packet : Packet) : Option Row :=
  if ctx.entry ∧ ctx.oracle = ctx.actor ∧ packet.hash > 0 ∧ fresh ctx packet.slot then
    match packet.data with
    | .mark level =>
      if t.kind = .shout ∧ ctx.now < t.expiry ∧ level ≥ 0 ∧ packet.slot > lastSlot s then
        some { s with floor := max s.floor level.toNat, last := some packet }
      else none
    | .final result =>
      if ctx.now ≥ t.expiry ∧ (s.status = 1 ∨ s.status = 2) ∧
          valid t result ∧ packet.slot > s.seriesSlot then
        some { s with status := 3, seriesSlot := packet.slot, result := some packet }
      else none
  else none

def post (t : Terms) (ctx : Context n) (s : Row) (pos : Option (Ticket n m)) (packet : Packet) :=
  match packet.data with
  | .mark _ => pos.bind fun ticket =>
      if ticket.closed = false then publish t ctx s packet else none
  | .final _ => publish t ctx s packet

inductive Route
  | shout | outperformance | expired
  deriving DecidableEq

def select (t : Terms) (ctx : Context n) (s : Row) (pos : Ticket n m) (route : Route) :=
  if ctx.assetOps ∧ pos.closed = false then
    match route with
    | .shout =>
      s.last.bind fun packet =>
        if pos.buyer = ctx.actor ∧ t.kind = .shout ∧ ctx.now < t.expiry ∧
            packet.hash > 0 ∧ fresh ctx packet.slot then some packet
        else none
    | .outperformance =>
      if pos.buyer = ctx.actor ∧ t.kind = .outperformance then s.result else none
    | .expired => s.result
  else none

def fraction (t : Terms) (notional floor : Nat) : Data → Nat × Nat
  | .mark level | .final (.shout level) =>
    (notional * (max floor level.toNat - t.strike), 10000)
  | .final (.outperformance _ _ base quote) =>
    (notional * (base - quote).toNat * t.multiplier, 10000 * 10000)

def price (t : Terms) (notional floor : Nat) (data : Data) :=
  let f := fraction t notional floor data
  Pricing.down f.1 f.2 t.tick

def exercise (c : Config n) (auth : Ledger.Admit n) (f : Factory n m p) (key : Fin p)
    (t : Terms) (ctx : Context n) (s : Row) (route : Route) :=
  (f.book.positions key).bind fun pos =>
    (select t ctx s pos route).bind fun packet =>
      execute c auth f ctx.actor (.close key (price t pos.notional s.floor packet.data))

def applyExercise (c : Config n) (auth : Ledger.Admit n) (f : Factory n m p) (key : Fin p)
    (t : Terms) (ctx : Context n) (s : Row) (route : Route) :=
  (exercise c auth f key t ctx s route).getD f

end Projection
open Projection

variable {c : Config n} {auth : Ledger.Admit n} {f g : Factory n m p} {key : Fin p}
  {t : Terms} {ctx : Context n} {s u : Row} {route : Route} {pos : Ticket n m} {packet : Packet}
  {now : Nat} {previous : Int}

abbrev Log (n : Nat) := List (Context n × Packet)

def highest : Log n → Nat
  | [] => 0
  | (_, msg) :: rest => match msg.data with
    | .mark level => max (highest rest) level.toNat
    | .final _ => highest rest

/-- Successful oracle calls during the ticket's open lifetime. Rejections
    leave this history unchanged. A visit is an eligible lifecycle update. -/
inductive History (t : Terms) (previous : Int) : Nat → Log n → Row → Prop where
  | initial (now : Nat) : History t previous now [] (start previous)
  | later {now later : Nat} {xs : Log n} {s : Row}
      (h : History t previous now xs s) (clock : now ≤ later) : History t previous later xs s
  | tick {now : Nat} {xs : Log n} {s : Row}
      (h : History t previous now xs s) : History t previous now xs (visit t now s)
  | update {ctx : Context n} {xs : Log n} {s u : Row} {packet : Packet}
      (h : History t previous ctx.now xs s) (ok : publish t ctx s packet = some u) :
      History t previous ctx.now ((ctx, packet) :: xs) u

variable {xs : Log n}

def Accepted (t : Terms) (previous : Int) (now : Nat) (ctx : Context n) (msg : Packet) :=
  ctx.now ≤ now ∧ ctx.entry ∧ ctx.oracle = ctx.actor ∧ msg.hash > 0 ∧
  msg.slot ≥ 0 ∧ ctx.now ≥ msg.slot ∧ (ctx.now : Int) - msg.slot ≤ ctx.stale ∧
  match msg.data with
  | .mark level => t.kind = .shout ∧ ctx.now < t.expiry ∧ level ≥ 0
  | .final result => ctx.now ≥ t.expiry ∧ valid t result ∧ msg.slot > previous

structure Evidence (t : Terms) (previous : Int) (now : Nat) (xs : Log n) (s : Row) : Prop where
  all : ∀ actor msg, (actor, msg) ∈ xs → Accepted t previous now actor msg
  peak : s.floor = highest xs
  latest : ∀ msg, s.last = some msg → (∃ actor, (actor, msg) ∈ xs) ∧ ∃ level, msg.data = .mark level
  final : ∀ msg, s.result = some msg → (∃ actor, (actor, msg) ∈ xs) ∧ ∃ result, msg.data = .final result
  replay : previous ≤ s.seriesSlot
  ready : s.result.isSome → s.status = 3

theorem posted {ticket : Option (Ticket n m)} (ok : post t ctx s ticket packet = some u) :
    publish t ctx s packet = some u ∧
      (∀ level, packet.data = .mark level → ∃ pos, ticket = some pos ∧ pos.closed = false) := by
  unfold post at ok
  split at ok
  · obtain ⟨pos, seen, accepted⟩ := Option.bind_eq_some_iff.mp ok
    split at accepted
    · rename_i active
      exact ⟨accepted, fun _ _ => ⟨_, seen, active⟩⟩
    · contradiction
  · rename_i shape
    exact ⟨ok, fun _ h => by simp [shape] at h⟩

theorem admitted (ok : publish t ctx s packet = some u) (bound : previous ≤ s.seriesSlot) :
    Accepted t previous ctx.now ctx packet := by
  unfold publish at ok
  split at ok
  · rename_i gate
    obtain ⟨entry, actor, positive, age⟩ := gate
    obtain ⟨lower, upper, lag⟩ := of_decide_eq_true age
    refine ⟨Nat.le_refl _, entry, actor, positive, lower, upper, lag, ?_⟩
    split at ok
    · split at ok
      · rename_i guard
        exact ⟨guard.1, guard.2.1, guard.2.2.1⟩
      · contradiction
    · split at ok
      · rename_i guard
        exact ⟨guard.1, guard.2.2.1, by omega⟩
      · contradiction
  · contradiction

theorem evidence (hist : History t previous now xs s) : Evidence t previous now xs s := by
  induction hist with
  | initial =>
    constructor <;> simp [start, highest]
  | later _ clock ih =>
    refine { ih with all := ?_ }
    intro actor msg seen
    have h := ih.all actor msg seen
    exact ⟨Nat.le_trans h.1 clock, h.2⟩
  | tick _ ih =>
    unfold visit
    split
    · rename_i guard
      exact { ih with ready := fun r => by have := ih.ready r; omega }
    · exact ih
  | @update context xs s u msg _ ok ih =>
    have accepted := admitted ok ih.replay
    have all : ∀ actor packet, (actor, packet) ∈ ((context, msg) :: xs) →
        Accepted t previous context.now actor packet := by
      intro actor packet seen
      rcases List.mem_cons.mp seen with eq | old
      · cases eq; exact accepted
      · exact ih.all _ _ old
    unfold publish at ok
    split at ok
    · split at ok
      · rename_i level mark
        split at ok
        · cases ok
          refine ⟨all, by simp [highest, mark, ih.peak], ?_, ?_, ih.replay, ih.ready⟩
          · intro other found
            cases found
            exact ⟨⟨_, List.mem_cons_self⟩, _, mark⟩
          · intro other found
            obtain ⟨⟨actor, seen⟩, data⟩ := ih.final _ found
            exact ⟨⟨actor, List.mem_cons_of_mem _ seen⟩, data⟩
        · contradiction
      · rename_i result final
        split at ok
        · rename_i guard
          cases ok
          refine ⟨all, by simp [highest, final, ih.peak], ?_, ?_,
            Int.le_trans ih.replay (Int.le_of_lt guard.2.2.2), fun _ => rfl⟩
          · intro other found
            obtain ⟨⟨actor, seen⟩, data⟩ := ih.latest _ found
            exact ⟨⟨actor, List.mem_cons_of_mem _ seen⟩, data⟩
          · intro other found
            cases found
            exact ⟨⟨_, List.mem_cons_self⟩, _, final⟩
        · contradiction
    · contradiction

theorem final_once (hist : History t previous now xs s) (stored : s.result = some packet)
    (other : Packet) (final : Final) (shape : other.data = .final final) :
    publish t ctx s other = none := by
  have done := (evidence hist).ready (by simp [stored])
  simp [publish, shape, done]

theorem slot_replay {level : Int} (shape : packet.data = .mark level)
    (old : packet.slot ≤ lastSlot s) : publish t ctx s packet = none := by
  simp [publish, shape, Int.not_lt_of_ge old]

def Rights (t : Terms) (ctx : Context n) (s : Row) (pos : Ticket n m) (route : Route) (msg : Packet) :=
  ctx.assetOps ∧ pos.closed = false ∧
  match route with
  | .shout => pos.buyer = ctx.actor ∧ t.kind = .shout ∧ ctx.now < t.expiry ∧
    s.last = some msg ∧ fresh ctx msg.slot ∧ ∃ level, msg.data = .mark level
  | .outperformance => pos.buyer = ctx.actor ∧ t.kind = .outperformance ∧ ctx.now ≥ t.expiry ∧
    s.result = some msg ∧ ∃ result, msg.data = .final result
  | .expired => ctx.now ≥ t.expiry ∧ s.result = some msg ∧ ∃ result, msg.data = .final result

def Published (t : Terms) (previous : Int) (now : Nat) (xs : Log n) (msg : Packet) :=
  ∃ actor, (actor, msg) ∈ xs ∧ Accepted t previous now actor msg

theorem authorized (hist : History t previous ctx.now xs s)
    (ok : select t ctx s pos route = some packet) :
    Rights t ctx s pos route packet ∧ Published t previous ctx.now xs packet := by
  have ev := evidence hist
  have ready (stored : s.result = some packet) :
      (ctx.now ≥ t.expiry ∧ s.result = some packet ∧ ∃ result, packet.data = .final result) ∧
      Published t previous ctx.now xs packet := by
    obtain ⟨⟨actor, seen⟩, result, shape⟩ := ev.final _ stored
    have cert := ev.all _ _ seen
    refine ⟨⟨?_, stored, _, shape⟩, _, seen, cert⟩
    unfold Accepted at cert
    rw [shape] at cert
    simp only at cert
    omega
  unfold select at ok
  split at ok
  · rename_i check
    cases route with
    | expired =>
      exact ⟨⟨check.1, check.2, (ready ok).1⟩, (ready ok).2⟩
    | outperformance =>
      simp only at ok
      split at ok
      · rename_i owner
        exact ⟨⟨check.1, check.2, owner.1, owner.2, (ready ok).1⟩, (ready ok).2⟩
      · contradiction
    | shout =>
      obtain ⟨msg, stored, tested⟩ := Option.bind_eq_some_iff.mp ok
      split at tested
      · rename_i owner
        cases tested
        obtain ⟨⟨actor, found⟩, data⟩ := ev.latest _ stored
        exact ⟨⟨check.1, check.2, owner.1, owner.2.1, owner.2.2.1, stored, owner.2.2.2.2, data⟩,
          _, found, ev.all _ _ found⟩
      · contradiction
  · contradiction

theorem highest_le_iff (xs : Log n) (limit : Nat) :
    highest xs ≤ limit ↔ ∀ ctx msg level, (ctx, msg) ∈ xs → msg.data = .mark level → level.toNat ≤ limit := by
  induction xs with
  | nil => simp [highest]
  | cons head tail ih =>
    obtain ⟨actor,msg⟩ := head
    cases tag : msg.data with
    | final =>
      simp only [highest, tag, ih, List.mem_cons]
      constructor
      · intro bound x y z mem eq
        rcases mem with pair | seen
        · cases pair; simp [tag] at eq
        · exact bound _ _ _ seen eq
      · exact fun h x y z seen => h x y z (.inr seen)
    | mark =>
      simp only [highest, tag, Nat.max_le, ih, List.mem_cons]
      constructor
      · intro bound x y z mem eq
        rcases mem with pair | seen
        · cases pair; rw [tag] at eq; cases eq; exact bound.2
        · exact bound.1 _ _ _ seen eq
      · exact fun h => ⟨fun x y z seen => h x y z (.inr seen), h _ _ _ (.inl rfl) tag⟩

theorem rounded (tick : 0 < t.tick) (notional floor : Nat) (data : Data) :
    let f := fraction t notional floor data
    let q := price t notional floor data
    q * f.2 ≤ f.1 ∧ f.1 < (q + t.tick) * f.2 ∧ t.tick ∣ q := by
  apply Pricing.floor_spec _ _ _ _ tick
  cases data with
  | mark => simp [fraction]
  | final result => cases result <;> simp [fraction]

theorem aligned (tick : 0 < t.tick) (notional floor : Nat) (data : Data) :
    let lock := Reserves.Options.bpsAmount notional t.multiplier t.tick
    let q := min (price t notional floor data) lock
    t.tick ∣ q ∧ t.tick ∣ lock - q := by
  have exactLock := (Pricing.floor_spec (notional * t.multiplier) 10000 t.tick (by decide) tick).2.2
  have exactQuote := (rounded tick notional floor data).2.2
  dsimp only [Reserves.Options.bpsAmount]
  suffices paid : t.tick ∣ min (price t notional floor data)
      (Pricing.down (notional * t.multiplier) 10000 t.tick) from ⟨paid, Nat.dvd_sub exactLock paid⟩
  by_cases le : price t notional floor data ≤ Pricing.down (notional * t.multiplier) 10000 t.tick
  · rw [Nat.min_eq_left le]
    exact exactQuote
  · rw [Nat.min_eq_right (Nat.le_of_not_ge le)]
    exact exactLock

theorem refinement (ok : exercise c auth f key t ctx s route = some g) :
    ∃ pos packet, f.book.positions key = some pos ∧ select t ctx s pos route = some packet ∧
      execute c auth f ctx.actor (.close key (price t pos.notional s.floor packet.data)) = some g := by
  obtain ⟨pos, seen, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨msg, choice, paid⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨_, _, seen, choice, paid⟩

/-- The precise, once-rounded quote uses every accepted shout level
    and the selected mark, or the nonnegative difference of signed
    returns. The collateral cap is applied after rounding. -/
theorem settlement (safe : Sound c f) (hist : History t previous ctx.now xs s)
    (ok : exercise c auth f key t ctx s route = some g) :
    Sound c g ∧ g.ledger.supply = f.ledger.supply ∧ excess c g = excess c f ∧
    ∃ pos packet, f.book.positions key = some pos ∧ Rights t ctx s pos route packet ∧
      Published t previous ctx.now xs packet ∧
      let q := min (price t pos.notional (highest xs) packet.data) pos.locked
      g.book.positions key = some { pos with locked := 0, paid := q, closed := true } ∧
      (g.book.seats pos.series).free + q = (f.book.seats pos.series).free + pos.locked ∧
      g.book.reserved + pos.locked = f.book.reserved ∧
      g.book.settled = f.book.settled + q ∧
      (if q = 0 then g.ledger = f.ledger else
        pos.buyer ≠ c.factory ∧
        Ledger.step auth f.ledger ⟨c.asset, .transfer c.factory pos.buyer q⟩ = some g.ledger) := by
  obtain ⟨pos, msg, seen, choice, paid⟩ := refinement ok
  obtain ⟨rights, issued⟩ := authorized hist choice
  obtain ⟨backed, supply, _, unchanged⟩ := preserves safe paid
  obtain ⟨row, found, _, funds⟩ := payout paid
  have same := Option.some.inj (seen.symm.trans found)
  subst row
  refine ⟨backed, supply, unchanged, pos, msg, seen, rights, issued, ?_⟩
  rw [← (evidence hist).peak]
  exact funds

theorem no_replay {later : Factory n m p} {withdrawals : Nat}
    (safe : Sound c f) (ok : exercise c auth f key t ctx s route = some g)
    (calls : OptionsCustody.History c g later withdrawals)
    (other : Context n) (terms : Terms) (row : Row) (path : Route) (grant : Ledger.Admit n) :
    exercise c grant later key terms other row path = none := by
  obtain ⟨_, _, _, _, closed⟩ := refinement ok
  cases h : exercise c grant later key terms other row path with
  | none => rfl
  | some next =>
    obtain ⟨_, _, _, _, paid⟩ := refinement h
    rw [OptionsCustody.no_replay safe closed calls other.actor grant _] at paid
    contradiction

theorem rollback (denied : exercise c auth f key t ctx s route = none) :
    applyExercise c auth f key t ctx s route = f := by simp [applyExercise, denied]

end SoraSwap.OptionsExercise
