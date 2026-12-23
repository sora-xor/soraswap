"""Check the uninterrupted price search and its indexed lookup representation.

AuctionTotals evaluates the whole grid in one pass and reads the rows at every
price. It is the reference that AuctionResume compares the resumable calls of
the current contract with. The book checker pins the stored fields and source.
See formal/AUCTION_TOTALS.md for the manual translation boundary.
"""
from __future__ import annotations

import re

import check_auction_book as book

CONTRACT = book.CONTRACT
MODEL = book.MODEL.with_name("AuctionTotals.lean")
SCAN = book.MODEL.with_name("AuctionScan.lean")
EPOCH = book.MODEL.with_name("AuctionEpoch.lean")


def definitions(lean: str, names: set[str] | None = None) -> str:
    lean = re.sub(r"/-.*?-/|--[^\n]*", "", lean, flags=re.S)
    lines = "\n".join(line.rstrip() for line in lean.splitlines() if line.strip())
    clauses = re.findall(
        r"^(?:abbrev|def|inductive|structure) [^\n]+(?:\n +[^\n]+)*", lines, flags=re.M)
    return "\n\n".join(row for row in clauses if names is None or row.split()[1] in names)


def lookups(scan: str, epoch: str) -> str:
    return (definitions(scan, {"Table", "Table.epoch", "Indexed", "table"})
            + "\n\n" + definitions(epoch, {"current"}))


INDEX = """structure Table where
  first : Option Nat
  name : Nat → Option Nat
  hasOwner : Nat → Bool
  storedEpoch : Nat → Option Nat
  slot : Nat → Slot

def Table.epoch (t : Table) (k : Nat) :=
  if t.hasOwner k then t.storedEpoch k else none

structure Indexed (t : Table) (c : Config) (b : Book n) (paid : List Nat) : Prop where
  first : t.first = some c.first
  rows : ∀ i o, b.rows[i]? = some o → t.name (c.first+i) = some o.id ∧
    t.epoch o.id = some c.epoch ∧ t.slot o.id = current paid o

def table (c : Config) (b : Book n) (paid : List Nat) : Table where
  first := some c.first
  name j := if j < c.first then none else (b.rows[j-c.first]?).map Row.id
  hasOwner k := (b.lookup k).isSome
  storedEpoch k := (b.lookup k).map fun _ => c.epoch
  slot k := ((b.lookup k).map fun x => current paid x.1).getD ⟨false,0,0,0⟩

def current (paid : List Nat) (o : Row n) : Slot :=
  if o.id ∈ paid then {o.slot with status := 3} else o.slot"""

MODEL_EQUATIONS = """abbrev Pair := Nat × Nat

def visit (t : Table) (key : Nat) (e : Epoch) (j : Nat) (acc : Pair) : Option Pair := do
  let id ← t.name j
  let x := t.slot id
  if x.status ≠ 1 then return acc
  let stored ← t.epoch id
  if stored ≠ key ∨ crosses e x = false then return acc
  let v := capacity e x
  if x.bid then return (acc.1 + v, acc.2)
  else return (acc.1, acc.2 + v)

def rows (t : Table) (key stop : Nat) (e : Epoch) : Nat → Nat → Pair → Option Pair
  | 0, _, acc => some acc
  | n+1, j, acc =>
    if j ≥ stop then some acc
    else (visit t key e j acc).bind (rows t key stop e n (j+1))

structure Totals where
  bid : Nat
  ask : Nat
  volume : Nat

def totals (t : Table) (key stop : Nat) (e : Epoch) : Option Totals := do
  let first ← t.first
  let (bid, ask) ← rows t key stop e 64 first (0,0)
  return ⟨bid, ask, min bid ask⟩

structure Record where
  first : Nat
  last : Nat
  matched : Nat
  gap : Nat
  bids : Nat
  asks : Nat

def imbalance (v : Totals) := if v.bid ≥ v.ask then v.bid - v.ask else v.ask - v.bid

def update (w : Record) (tick : Nat) (v : Totals) : Record :=
  if v.volume > w.matched ∨ (v.volume = w.matched ∧ imbalance v < w.gap) then
    ⟨tick,tick,v.volume,imbalance v,v.bid,v.ask⟩
  else if v.volume = w.matched ∧ imbalance v = w.gap then {w with last := tick}
  else w

def sweep (read : Nat → Option Totals) (g : Grid) : Nat → Nat → Record → Option Record
  | 0, _, w => some w
  | n+1, tick, w => do
    if tick > g.upper then return w
    let v ← read tick
    let best := update w tick v
    if tick = g.upper then return best
    sweep read g n (tick + g.spacing) best

def finish (read : Nat → Option Totals) (g : Grid) (w : Record) : Option Epoch := do
  if w.matched = 0 then return blank g 0
  let steps := (w.last - w.first) / g.spacing / 2
  if steps > 0 then
    let mid := w.first + steps * g.spacing
    let v ← read mid
    if v.volume = w.matched ∧ imbalance v = w.gap then
      return Cache.store g mid w.matched (v.bid, v.ask)
  return Cache.store g w.first w.matched (w.bids, w.asks)

def clearing (t : Table) (key stop : Nat) (g : Grid) : Option Epoch :=
  let read := fun tick => totals t key stop (blank g tick)
  (sweep read g 64 g.lower ⟨0,0,0,0,0,0⟩).bind (finish read g)

def invoke (t : Table) (key stop active : Nat) (g : Grid) (native : Bool)
    (status deadline now : Nat) : Option Action := do
  if status ≠ 1 then
    if native then return ⟨none,true⟩ else none
  else if now < deadline then
    if native then return ⟨none,false⟩ else none
  else
    let e ← if active = 0 then some (blank g 0) else clearing t key stop g
    return ⟨some (e,now),native⟩

def Readable (t : Table) (j : Nat) :=
  ∃ id, t.name j = some id ∧
    ((t.slot id).status = 1 → t.hasOwner id = true ∧ (t.storedEpoch id).isSome)"""


def check(source: str, model: str, scan: str | None = None, epoch: str | None = None) -> None:
    book.check(source, book.MODEL.read_text())
    if lookups(SCAN.read_text() if scan is None else scan,
               EPOCH.read_text() if epoch is None else epoch) != INDEX:
        raise ValueError("review changed auction table reads")
    if model.count("namespace Projection") != 1 or definitions(model) != MODEL_EQUATIONS:
        raise ValueError("review changed AuctionTotals projection")


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text())
    print("Epoch auction reference search and indexed lookups match their reviewed projections")
