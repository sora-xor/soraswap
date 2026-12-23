/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionTotals

/-!
Nominal rejections of the two EpochAuction close calls. The additional
location in Cause is a proof witness. The contract reports only the error.
Assume an admitted call, stable map lookups, representable arithmetic and
successful host operations except for the modeled absent definitions.
-/
namespace SoraSwap.AuctionErrors

open AuctionScan (Table Indexed)
open AuctionSettlement (Epoch)
open AuctionSettlement.Projection (capacity)
open AuctionClose
open AuctionClose.Projection (Grid Action blank)
open AuctionTotals (Readable)
open AuctionTotals.Projection (Pair Totals Record imbalance update)

namespace Projection

inductive EpochAuctionError where
  | EpochNotActive | EpochNotClosed | OrderMissing | OrderIndexCorrupt | AssetDefinitionMissing
  deriving DecidableEq

def code : EpochAuctionError → Nat
  | .EpochNotActive => 7
  | .EpochNotClosed => 8
  | .OrderMissing => 24
  | .OrderIndexCorrupt => 28
  | .AssetDefinitionMissing => 35

inductive Cause where
  | inactive | early | base | quote | first
  | index (j : Nat)
  | owner (j id : Nat)
  | epoch (j id : Nat)
  deriving DecidableEq

def nominal : Cause → EpochAuctionError
  | .inactive => .EpochNotActive
  | .early => .EpochNotClosed
  | .base | .quote => .AssetDefinitionMissing
  | .first | .index _ => .OrderIndexCorrupt
  | .owner _ _ | .epoch _ _ => .OrderMissing

abbrev Side := Nat → Int

def encode (t : Table) : Side := fun id => if (t.slot id).bid then 1 else 2

-- The older table has a Boolean side. Preserve the status and all required
-- reads, giving an unknown side zero capacity on the old interface.
def normalize (t : Table) (side : Side) : Table :=
  {t with slot := fun id =>
    let x := t.slot id
    {x with bid := decide (side id = 1), amount := if side id = 1 ∨ side id = 2 then x.amount else 0}}

def visit (t : Table) (side : Side) (key : Nat) (e : Epoch) (j : Nat) (a : Pair) :
    Except Cause Pair :=
  match t.name j with
  | none => .error (.index j)
  | some id =>
    let x := t.slot id
    if x.status ≠ 1 then .ok a
    else if t.hasOwner id = false then .error (.owner j id)
    else match t.storedEpoch id with
    | none => .error (.epoch j id)
    | some stored =>
      if stored ≠ key then .ok a
      else if side id = 1 ∧ x.limit ≥ e.tick then
        .ok (a.1 + capacity e {x with bid := true}, a.2)
      else if side id = 2 ∧ x.limit ≤ e.tick then
        .ok (a.1, a.2 + capacity e {x with bid := false})
      else .ok a

def rows (t : Table) (side : Side) (key stop : Nat) (e : Epoch) :
    Nat → Nat → Pair → Except Cause Pair
  | 0, _, a => .ok a
  | n+1, j, a =>
    if j ≥ stop then .ok a
    else (visit t side key e j a).bind (rows t side key stop e n (j+1))

def totals (t : Table) (side : Side) (key stop : Nat) (e : Epoch) : Except Cause Totals :=
  match t.first with
  | none => .error .first
  | some first => (rows t side key stop e 64 first (0,0)).bind fun v =>
    .ok ⟨v.1, v.2, min v.1 v.2⟩

def sweep (read : Nat → Except Cause Totals) (g : Grid) :
    Nat → Nat → Record → Except Cause Record
  | 0, _, w => .ok w
  | n+1, tick, w =>
    if tick > g.upper then .ok w
    else (read tick).bind fun v =>
      let best := update w tick v
      if tick = g.upper then .ok best else sweep read g n (tick + g.spacing) best

def finish (read : Nat → Except Cause Totals) (g : Grid) (w : Record) : Except Cause Epoch :=
  if w.matched = 0 then .ok (blank g 0)
  else
    let steps := (w.last - w.first) / g.spacing / 2
    let fallback := Cache.store g w.first w.matched (w.bids, w.asks)
    if steps > 0 then
      let mid := w.first + steps * g.spacing
      (read mid).bind fun v =>
        if v.volume = w.matched ∧ imbalance v = w.gap then
          .ok (Cache.store g mid w.matched (v.bid, v.ask))
        else .ok fallback
    else .ok fallback

def clearing (t : Table) (side : Side) (key stop : Nat) (g : Grid) : Except Cause Epoch :=
  let read := fun tick => totals t side key stop (blank g tick)
  (sweep read g 64 g.lower ⟨0,0,0,0,0,0⟩).bind (finish read g)

def invoke (t : Table) (side : Side) (key stop active : Nat) (g : Grid) (native : Bool)
    (status deadline now : Nat) (base quote : Bool) : Except Cause Action :=
  if status ≠ 1 then
    if native then .ok ⟨none,true⟩ else .error .inactive
  else if now < deadline then
    if native then .ok ⟨none,false⟩ else .error .early
  else if active = 0 then .ok ⟨some (blank g 0,now),native⟩
  else if base = false then .error .base
  else if quote = false then .error .quote
  else (clearing t side key stop g).bind fun e => .ok ⟨some (e,now),native⟩

def report : Except Cause Action → Except EpochAuctionError Action
  | .ok a => .ok a
  | .error f => .error (nominal f)

end Projection

open Projection

variable {t : Table} {side : Side} {e : Epoch} {a : Pair} {g : Grid}
  {key stop fuel j active status deadline now : Nat} {native base quote : Bool} {f : Cause}

section Erasure

private theorem chain {α β : Type} (x : Except Cause α) (k : α → Except Cause β) :
    (x.bind k).toOption = x.toOption.bind (fun v => (k v).toOption) := by
  cases x <;> rfl

private theorem ok {α : Type} (x : α) : (Except.ok (ε := Cause) x).toOption = some x := rfl
private theorem err {α : Type} (x : Cause) : (Except.error (α := α) x).toOption = none := rfl

theorem normalized (t : Table) : normalize t (encode t) = t := by
  have h : (normalize t (encode t)).slot = t.slot := by
    funext id
    cases h : t.slot id with
    | mk b amount limit status => cases b <;> simp [normalize, encode, h]
  exact congrArg (fun z => {t with slot := z}) h

theorem erase_visit :
    (visit t side key e j a).toOption =
      AuctionTotals.Projection.visit (normalize t side) key e j a := by
  cases n : t.name j with
  | none => simp [visit, AuctionTotals.Projection.visit, normalize, n, Except.toOption]
  | some id =>
    by_cases live : (t.slot id).status = 1
    · cases owner : t.hasOwner id <;> cases epoch : t.storedEpoch id <;>
        simp [visit, AuctionTotals.Projection.visit, normalize, n, live, Table.epoch, owner,
          epoch, err]
      rename_i stored
      by_cases eq : stored = key
      · by_cases bid : side id = 1
        · by_cases yes : (t.slot id).limit ≥ e.tick <;>
            simp [eq, bid, AuctionSettlement.Projection.crosses, yes, ok]
        · by_cases ask : side id = 2
          · by_cases yes : (t.slot id).limit ≤ e.tick <;>
              simp [eq, ask, AuctionSettlement.Projection.crosses, yes, ok]
          · simp [eq, bid, ask, capacity, AuctionSettlement.Projection.whole, ok]
      · simp [eq, ok]
    · simp [visit, AuctionTotals.Projection.visit, normalize, n, live, Except.toOption]

theorem erase_rows :
    (rows t side key stop e fuel j a).toOption =
      AuctionTotals.Projection.rows (normalize t side) key stop e fuel j a := by
  induction fuel generalizing j a with
  | zero => rfl
  | succ n ih =>
    simp only [rows, AuctionTotals.Projection.rows]
    split
    · rfl
    · simp only [chain, erase_visit, ih]

theorem erase_totals :
    (totals t side key stop e).toOption =
      AuctionTotals.Projection.totals (normalize t side) key stop e := by
  have first : (normalize t side).first = t.first := rfl
  cases h : t.first <;> simp only [totals, AuctionTotals.Projection.totals, first, h,
    chain, erase_rows, ok, err, bind, Option.bind]
  rfl

variable {read : Nat → Except Cause Totals} {w : Record}

private theorem erase_sweep :
    (sweep read g fuel j w).toOption =
      AuctionTotals.Projection.sweep (fun k => (read k).toOption) g fuel j w := by
  induction fuel generalizing j w with
  | zero => rfl
  | succ n ih =>
    simp only [sweep, AuctionTotals.Projection.sweep]
    split
    · rfl
    · rw [chain]
      cases read j <;> simp only [bind, Option.bind, ok, err]
      split
      · rfl
      · exact ih

private theorem erase_finish :
    (finish read g w).toOption =
      AuctionTotals.Projection.finish (fun k => (read k).toOption) g w := by
  unfold finish AuctionTotals.Projection.finish
  split
  · rfl
  dsimp only
  split
  · rw [chain]
    cases read (w.first + (w.last - w.first) / g.spacing / 2 * g.spacing) <;>
      simp only [bind, Option.bind, ok, err]
    split <;> rfl
  · rfl

theorem erase_clearing :
    (clearing t side key stop g).toOption =
      AuctionTotals.Projection.clearing (normalize t side) key stop g := by
  simp only [clearing, AuctionTotals.Projection.clearing, chain, erase_sweep, erase_finish,
    erase_totals]

theorem erase_invoke :
    (invoke t side key stop active g native status deadline now true true).toOption =
      AuctionTotals.Projection.invoke (normalize t side) key stop active g native status deadline now := by
  simp only [invoke, AuctionTotals.Projection.invoke, Bool.true_eq_false, ite_false]
  split
  · cases native <;> rfl
  split
  · cases native <;> rfl
  split
  · rfl
  · rw [chain, erase_clearing]; rfl

theorem ordinary :
    (invoke t (encode t) key stop active g native status deadline now true true).toOption =
      AuctionTotals.Projection.invoke t key stop active g native status deadline now := by
  rw [erase_invoke, normalized]

end Erasure

/-- One faulty index. When both order fields are missing the owner is
    the first failed check, even for an invalid side or a noncrossing price. -/
def Broken (t : Table) (j : Nat) (f : Cause) : Prop :=
  match t.name j with
  | none => f = .index j
  | some id => (t.slot id).status = 1 ∧
    ((t.hasOwner id = false ∧ f = .owner j id) ∨
      (t.hasOwner id = true ∧ t.storedEpoch id = none ∧ f = .epoch j id))

def First (t : Table) (stop fuel j : Nat) (f : Cause) : Prop :=
  ∃ u, j ≤ u ∧ u < stop ∧ u < j + fuel ∧
    (∀ i, j ≤ i → i < u → Readable t i) ∧ Broken t u f

def Fault (t : Table) (stop : Nat) (f : Cause) : Prop :=
  (t.first = none ∧ f = .first) ∨ ∃ j, t.first = some j ∧ First t stop 64 j f

theorem visit_error : visit t side key e j a = .error f ↔ Broken t j f := by
  cases h : t.name j with
  | none => simp [visit, Broken, h, eq_comm]
  | some id =>
    by_cases live : (t.slot id).status = 1
    · cases owner : t.hasOwner id <;> cases epoch : t.storedEpoch id <;>
        simp [visit, Broken, h, live, owner, epoch, eq_comm]
      repeat' first | split | simp
    · simp [visit, Broken, h, live]

private theorem readable :
    (visit t side key e j a).toOption.isSome = true ↔ Readable t j := by
  rw [erase_visit, AuctionTotals.visit_ok]
  rfl

private theorem first_succ (more : j < stop) :
    First t stop (fuel+1) j f ↔ Broken t j f ∨ Readable t j ∧ First t stop fuel (j+1) f := by
  constructor
  · rintro ⟨u, lo, hi, bound, prior, bad⟩
    by_cases here : u = j
    · exact .inl (here ▸ bad)
    · exact .inr ⟨prior j (by omega) (by omega), u, by omega, hi, by omega,
        fun i le lt => prior i (by omega) lt, bad⟩
  · rintro (bad | ⟨ok, u, lo, hi, bound, prior, bad⟩)
    · exact ⟨j, Nat.le_refl _, more, by omega, fun i le lt => by omega, bad⟩
    · refine ⟨u, by omega, hi, by omega, ?_, bad⟩
      intro i le lt
      by_cases here : i = j
      · exact here.symm ▸ ok
      exact prior i (by omega) lt

theorem rows_error : rows t side key stop e fuel j a = .error f ↔ First t stop fuel j f := by
  induction fuel generalizing j a with
  | zero => simp [rows, First]; omega
  | succ n ih =>
    by_cases done : j ≥ stop
    · simp [rows, First, done]; omega
    rw [rows, ite_eq_right done, first_succ (Nat.lt_of_not_ge done),
      ← visit_error (side := side) (key := key) (e := e) (a := a),
      ← readable (side := side) (key := key) (e := e) (a := a)]
    cases visit t side key e j a <;> simp [Except.toOption, Except.bind, ih]

theorem totals_error : totals t side key stop e = .error f ↔ Fault t stop f := by
  cases h : t.first with
  | none => simp [totals, Fault, h, eq_comm]
  | some i =>
    simp only [totals, Fault, h, reduceCtorEq, false_and, false_or, Option.some.injEq,
      exists_eq_left']
    rw [← rows_error (side := side) (key := key) (e := e) (a := (0,0))]
    cases rows t side key stop e 64 i (0,0) <;> simp [Except.bind]

/-- Changing prices, scales, the compared epoch or any side cannot change
    the first failed read. This statement requires no completeness premise. -/
theorem price_independent (other : Epoch) (otherSide : Side) (otherKey : Nat) :
    totals t side key stop e = .error f ↔ totals t otherSide otherKey stop other = .error f := by
  rw [totals_error, totals_error]

/-- A failure of the full bounded search, including the midpoint call,
    must already have occurred at the first price. -/
theorem clearing_error (ordered : g.lower ≤ g.upper) :
    clearing t side key stop g = .error f ↔ Fault t stop f := by
  have complete :
      (totals t side key stop (blank g g.lower)).toOption.isSome = true ↔
      (clearing t side key stop g).toOption.isSome = true := by
    rw [erase_totals, erase_clearing, AuctionTotals.totals_ok, AuctionTotals.clearing_ok ordered]
  rw [← totals_error (side := side) (key := key) (e := blank g g.lower)]
  cases h : totals t side key stop (blank g g.lower) with
  | error x =>
    unfold clearing
    dsimp only
    rw [show 64 = 63+1 from rfl, sweep, ite_eq_right (Nat.not_lt.mpr ordered), h]
    simp [Except.bind]
  | ok x =>
    rw [h] at complete
    cases c : clearing t side key stop g <;> simp [c, Except.toOption] at complete ⊢

def Reason (t : Table) (stop active : Nat) (native : Bool) (status deadline now : Nat)
    (base quote : Bool) (f : Cause) : Prop :=
  if status ≠ 1 then native = false ∧ f = .inactive
  else if now < deadline then native = false ∧ f = .early
  else if active = 0 then False
  else if base = false then f = .base
  else if quote = false then f = .quote
  else Fault t stop f

theorem invoke_error (ordered : g.lower ≤ g.upper) :
    invoke t side key stop active g native status deadline now base quote = .error f ↔
      Reason t stop active native status deadline now base quote f := by
  unfold invoke Reason
  split
  · cases native <;> simp [eq_comm]
  split
  · cases native <;> simp [eq_comm]
  split
  · simp
  split
  · simp [eq_comm]
  split
  · simp [eq_comm]
  rw [← clearing_error (side := side) (key := key) ordered]
  cases clearing t side key stop g <;> simp [Except.bind]

theorem nominal_error (ordered : g.lower ≤ g.upper) (label : EpochAuctionError) :
    report (invoke t side key stop active g native status deadline now base quote) = .error label ↔
    ∃ x, Reason t stop active native status deadline now base quote x ∧ nominal x = label := by
  simp only [← invoke_error (side := side) (key := key) ordered]
  cases invoke t side key stop active g native status deadline now base quote <;> simp [report]

theorem unique_code (x y : EpochAuctionError) : code x = code y ↔ x = y := by
  cases x <;> cases y <;> decide

theorem inactive (off : status ≠ 1) :
    invoke t side key stop active g native status deadline now base quote =
      if native then .ok ⟨none,true⟩ else .error .inactive := by
  simp [invoke, off]

theorem early (before : now < deadline) :
    invoke t side key stop active g native 1 deadline now base quote =
      if native then .ok ⟨none,false⟩ else .error .early := by
  simp [invoke, before]

theorem empty (due : deadline ≤ now) :
    invoke t side key stop 0 g native 1 deadline now base quote =
      .ok ⟨some (blank g 0,now),native⟩ := by
  simp [invoke, Nat.not_lt.mpr due]

open AuctionBook.Projection (Book Config nextIndex slots)

theorem reachable {n : Nat} {c : Config} {b : Book n} {p : Pool n}
    {origin initial : Ledger.State n}
    (history : AuctionBook.Reachable p c origin b initial) (indexed : Indexed t c b [])
    (due : c.deadline ≤ now) :
    invoke t (encode t) c.epoch (nextIndex c b) b.active c.grid native 1 c.deadline now true true =
      .ok ⟨some (AuctionClose.Projection.compute c.grid (slots b), now),native⟩ := by
  have h := ordinary (t := t) (key := c.epoch) (stop := nextIndex c b)
    (active := b.active) (g := c.grid) (native := native) (status := 1)
    (deadline := c.deadline) (now := now)
  rw [AuctionTotals.closed history indexed] at h
  simp [AuctionClose.Projection.close, Nat.not_lt.mpr due] at h
  cases r : invoke t (encode t) c.epoch (nextIndex c b) b.active c.grid native 1 c.deadline now
      true true <;> simp [r, Except.toOption] at h ⊢
  exact h

end SoraSwap.AuctionErrors
