/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionCrossing
import SoraSwap.AuctionSweep
import SoraSwap.AuctionFinish

/-!
Compose the price and order loops, their two calls to totals_at_tick and
the final midpoint test. The result also covers a failed indexed lookup.
The entry loads of the scales, first option and computed lot, faithful
arithmetic and storage, and the interprocedural frame cuts are assumptions.
-/
namespace SoraSwap.AuctionGrid
open AuctionClose AuctionClose.Projection
open AuctionBook.Projection (Book Config nextIndex slots)
open AuctionScan (Table Indexed)
open AuctionSettlement (Epoch Slot)
open AuctionErrors.Projection (Cause Side encode totals clearing sweep)
open AuctionTotals.Projection (Record Totals)
open AuctionSweep (Read)

structure Image where
  table : Table
  side : Side
  key : Nat
  stop : Nat
  absent : Nat → Bool
  missing : AuctionCrossing.Missing

def entry (t : Table) (e : Epoch) : AuctionLoop.State where
  regs := fun i => match i with
    | 8 => .first t.first
    | 9 => .qty (AuctionSettlement.Projection.lot e)
    | 23 => .int (e.baseScale.getD 28).val
    | 24 => .int e.tick
    | 31 => .stack
    | _ => .unused
  frame := fun i => if i = 16 then .result else .unused
  output := fun _ => .unused

def readAt (i : Image) (g : Grid) (tick : Nat) :=
  let e := blank g tick
  let tail := AuctionCrossing.tail i.table i.side e i.missing
  AuctionLoop.execute i.stop (AuctionReads.body i.table i.absent i.key tail) (entry i.table e)

def spec (i : Image) (g : Grid) : Read :=
  fun tick => totals i.table i.side i.key i.stop (blank g tick)

/-- A total mathematical reader extends the operational reader only at
    unobserved inputs. In particular there is no value assigned to an
    unsuccessful execution on a positive price. -/
def Extends (i : Image) (g : Grid) (read : Read) :=
  ∀ tick, 0 < tick → readAt i g tick = some (read tick)

theorem supplied (i : Image) (g : Grid) : Extends i g (spec i g) := by
  intro tick pos
  exact AuctionCrossing.linked (s := entry i.table (blank g tick)) (e := blank g tick)
    ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl pos

def run (read : Read) (g : Grid) : Option (Except Cause Epoch) := do
  match ← AuctionSweep.run read g with
  | .error f => return .error f
  | .ok w => AuctionFinish.run read g w

def Executes (i : Image) (g : Grid) (out : Except Cause Epoch) :=
  ∃ read, Extends i g read ∧ run read g = some out

theorem sweep_eq (g : Grid) (a b : Read) (agree : ∀ j, 0 < j → a j = b j)
    (fuel tick : Nat) (w : Record) (pos : 0 < tick) :
    sweep a g fuel tick w = sweep b g fuel tick w := by
  induction fuel generalizing tick w with
  | zero => rfl
  | succ n ih =>
    rw [sweep, sweep, agree _ pos]
    split
    · rfl
    · cases b tick with
      | error f => rfl
      | ok v =>
        simp only [Except.bind]
        split
        · rfl
        exact ih _ _ (by omega)

theorem evaluated {i : Image} {g : Grid} {read : Read}
    (lower : 0 < g.lower) (space : 0 < g.spacing) (supplies : Extends i g read) :
    run read g = some (clearing i.table i.side i.key i.stop g) := by
  have agree : ∀ j, 0 < j → read j = spec i g j := fun j hj =>
    Option.some.inj ((supplies j hj).symm.trans (supplied i g j hj))
  unfold run
  rw [AuctionSweep.linked, sweep_eq _ _ _ agree _ _ _ lower]
  change _ = some ((sweep (spec i g) g 64 g.lower ⟨0,0,0,0,0,0⟩).bind
    (AuctionErrors.Projection.finish (spec i g) g))
  cases sweep (spec i g) g 64 g.lower ⟨0,0,0,0,0,0⟩ with
  | error f => rfl
  | ok w =>
    simp only [bind, Option.bind, Except.bind]
    rw [AuctionFinish.reader_eq read (spec i g) g w space
      (fun j lo _ _ => agree j (by omega))]
    exact AuctionFinish.linked _ _ _

theorem exact_result {i : Image} {g : Grid} {out : Except Cause Epoch}
    (lower : 0 < g.lower) (space : 0 < g.spacing) :
    Executes i g out ↔ clearing i.table i.side i.key i.stop g = out := by
  constructor
  · rintro ⟨r, h, same⟩
    exact Option.some.inj ((evaluated lower space h).symm.trans same)
  · rintro rfl
    exact ⟨_, supplied i g, evaluated lower space (supplied i g)⟩

theorem first_fault {i : Image} {g : Grid} {f : Cause} (grid : legal g) :
    Executes i g (.error f) ↔ AuctionErrors.Fault i.table i.stop f := by
  rw [exact_result grid.1 grid.2.2.1, AuctionErrors.clearing_error grid.2.1]

variable {n : Nat} {p : Pool n} {c : Config} {b : Book n} {t : Table}
  {before locked : Ledger.State n} {absent : Nat → Bool} {missing : AuctionCrossing.Missing}

def snapshot (t : Table) (c : Config) (b : Book n) (a : Nat → Bool)
    (m : AuctionCrossing.Missing) : Image :=
  ⟨t, encode t, c.epoch, nextIndex c b, a, m⟩

theorem winner (history : AuctionBook.Reachable p c before b locked)
    (indexed : Indexed t c b []) (out : Except Cause Epoch) :
    Executes (snapshot t c b absent missing) c.grid out ↔
      out = .ok (compute c.grid (slots b)) := by
  have grid := (AuctionBook.safe history).grid
  rw [exact_result grid.1 grid.2.2.1]
  have h := AuctionErrors.erase_clearing (t := t) (side := encode t) (key := c.epoch)
    (stop := nextIndex c b) (g := c.grid)
  rw [AuctionErrors.normalized, AuctionTotals.computed history indexed] at h
  simp only [snapshot]
  cases eq : clearing t (encode t) c.epoch (nextIndex c b) c.grid <;>
    simp [eq, Except.toOption] at h ⊢
  rw [h, eq_comm]

theorem reserves {e : Epoch} {k : Nat} {final : Ledger.State n} {ys : List Slot}
    (history : AuctionBook.Reachable p c before b locked)
    (indexed : Indexed t c b [])
    (selected : Executes (snapshot t c b absent missing) c.grid (.ok e))
    (payments : History p e locked (slots b) final ys k) :
    held p e (before.balance p.base p.vault) (before.balance p.quote p.vault) final (pending e [] ys) ∧
    liveCount ys + k = b.active ∧ ys.length ≤ 64 := by
  have eq := Except.ok.inj ((winner history indexed _).mp selected)
  apply AuctionTotals.reserves (native := false) (now := c.deadline) (time := c.deadline)
    (disable := false) history indexed _ payments
  rw [AuctionTotals.closed history indexed, eq]
  simp [close]

end SoraSwap.AuctionGrid
