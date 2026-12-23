"""Verify the ordered close guards and their EpochAuctionError identities.

Require the declared error identities and instantiate the Lean codes from that
same declaration. AuctionErrors is the search of the retained baseline image,
which reads the rows again at every price. check_auction_resume binds the calls
of the current contract to AuctionResume, which names its causes by these codes.
See formal/AUCTION_ERRORS.md for the interpretation of raw side tags.
"""
from __future__ import annotations

import re
from string import Template

import check_auction_totals as totals
from verify_contract_proofs import permission_tokens as tokens

CONTRACT = totals.CONTRACT
MODEL = totals.MODEL.with_name("AuctionErrors.lean")
NAMES = """
IdenticalAssets AuctionOwnerMismatch AuctionGuardianMismatch AuctionPaused InvalidPaused
EpochActive EpochNotActive EpochNotClosed EpochNotStarted EpochClosed StaleEpoch
InvalidStartSlot InvalidEndSlot InvalidLowerTick InvalidUpperTick InvalidTickStep TooManyTicks
InvalidMaxOrders EpochOrderCap InvalidSide InvalidAmount InvalidLimitTick OrderExists
OrderMissing OrderOwnerMismatch OrderNotActive OrderSettled OrderIndexCorrupt
EpochAccountingInvariant CustodyAccountIsOwner StaleStartSlot MisalignedTickGrid
LimitTickOutsideGrid LimitTickMisaligned AssetDefinitionMissing SelfTransfer
""".split()
CLOSE = ("EpochNotActive", "EpochNotClosed", "OrderMissing", "OrderIndexCorrupt",
         "AssetDefinitionMissing")


def codes(source: str) -> str:
    words = tokens(source)
    header = tokens("""seiyaku EpochAuction {
        permission Admin; permission AssetOps; permission Entry;
        error enum EpochAuctionError {""")
    if words[:len(header)] != header or words.count("enum") != 1:
        raise ValueError("review changed EpochAuctionError declaration")
    i = len(header)
    lines = []
    for value, name in enumerate(NAMES, 1):
        if words[i:i+4] != [name, "=", str(value), ","]:
            raise ValueError(f"review changed EpochAuctionError::{name}")
        if name in CLOSE:
            lines.append(f"  | .{name} => {words[i+2]}")
        i += 4
    if words[i:i+1] != ["}"]:
        raise ValueError("review additional EpochAuctionError identity")
    return "\n".join(lines)


PROJECTION = Template("""import SoraSwap.AuctionTotals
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
$codes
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
  | .error f => .error (nominal f)""")

PREDICATES = """def Broken (t : Table) (j : Nat) (f : Cause) : Prop :=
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

def Reason (t : Table) (stop active : Nat) (native : Bool) (status deadline now : Nat)
    (base quote : Bool) (f : Cause) : Prop :=
  if status ≠ 1 then native = false ∧ f = .inactive
  else if now < deadline then native = false ∧ f = .early
  else if active = 0 then False
  else if base = false then f = .base
  else if quote = false then f = .quote
  else Fault t stop f"""


def check(source: str, model: str) -> None:
    models(model, codes(source))
    totals.check(source, totals.MODEL.read_text())


# The five labels a close can report, with the values EpochAuctionError
# has declared since the retained baseline image was compiled.
CLOSE_CODES = """  | .EpochNotActive => 7
  | .EpochNotClosed => 8
  | .OrderMissing => 24
  | .OrderIndexCorrupt => 28
  | .AssetDefinitionMissing => 35"""


def models(model: str, labels: str = CLOSE_CODES) -> None:
    """Check the reference search without reading a contract source."""
    if labels != CLOSE_CODES:
        raise ValueError("review changed close error codes")
    expected = PROJECTION.substitute(codes=labels)
    lean = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    head, _, rest = lean.partition("end Projection")
    actual = "\n".join(line.rstrip() for line in head.splitlines() if line.strip())
    if actual != expected or lean.count("end Projection") != 1:
        raise ValueError("review changed auction error projection")
    if totals.definitions(rest) != PREDICATES:
        raise ValueError("review changed first-failure predicates")


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text())
    print("Epoch auction error identities and codes match the reference search")
