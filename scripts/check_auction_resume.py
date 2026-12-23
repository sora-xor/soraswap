#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bind the resumable epoch close to AuctionResume.Projection.

check_auction_close pins every statement of the search, the close and the two
entrypoints. check_auction_book pins the stored fields and the guards that
freeze the rows from the deadline on. Here we pin the operational equations,
the only writers of the seven sweep fields, and their values at a new epoch.
Integers are unbounded in the model: ticks and slots stay far below the VM's
signed 512-bit domain. Heap and gas are measured by koto, not proved.
"""
from __future__ import annotations

import re

import check_auction_errors as errors
import check_auction_totals as totals
from check_asset_access import declarations
from contract_projection import reviewed_tokens

CONTRACT = totals.CONTRACT
MODEL = totals.MODEL.with_name("AuctionResume.lean")
FIELDS = ("EpochSweepTick", "EpochSweepFirstBest", "EpochSweepLastBest", "EpochSweepBase",
          "EpochSweepImbalance", "EpochSweepBid", "EpochSweepAsk")
WRITERS = {"hajimari": FIELDS, "configure_epoch": FIELDS, "advance_clearing": FIELDS}

EQUATIONS = """def add (e : Epoch) (side : Int) (x : Slot) (a : Pair) : Pair :=
  if side = 1 ∧ x.limit ≥ e.tick then (a.1 + capacity e {x with bid := true}, a.2)
  else if side = 2 ∧ x.limit ≤ e.tick then (a.1, a.2 + capacity e {x with bid := false})
  else a

def rows (t : Table) (side : Side) (key stop : Nat) (e : Epoch) :
    Nat → Nat → Pair → Except Cause Pair
  | 0, _, a => .ok a
  | n+1, j, a =>
    if j ≥ stop then .ok a
    else match t.name j with
    | none => .error (.index j)
    | some id =>
      let x := t.slot id
      rows t side key stop e n (j+1)
        (if x.status = 1 ∧ (t.storedEpoch id).getD 0 = key then add e (side id) x a else a)

def totals (t : Table) (side : Side) (key stop : Nat) (e : Epoch) : Except Cause Totals :=
  match t.first with
  | none => .error .first
  | some first => (rows t side key stop e 64 first (0,0)).bind fun v =>
    .ok ⟨v.1, v.2, min v.1 v.2⟩

structure Progress where
  tick : Nat
  best : Record

def start (g : Grid) : Progress := ⟨g.lower, ⟨0,0,0,0,0,0⟩⟩

def pass (read : Nat → Except Cause Totals) (g : Grid) (size : Nat) :
    Nat → Nat → Progress → Except Cause Progress
  | 0, _, p => .ok p
  | n+1, step, p =>
    if p.tick > g.upper ∨ (step > 0 ∧ (step + 1) * size > 64) then .ok p
    else (read p.tick).bind fun v =>
      pass read g size n (step+1) ⟨p.tick + g.spacing, update p.best p.tick v⟩

def settle (read : Nat → Except Cause Totals) (g : Grid) (w : Record) : Except Cause Epoch :=
  let steps := (w.last - w.first) / g.spacing / 2
  let fallback := Cache.store g w.first w.matched (w.bids, w.asks)
  if steps > 0 ∧ w.matched > 0 then
    let mid := w.first + steps * g.spacing
    (read mid).bind fun v =>
      if v.volume = w.matched ∧ imbalance v = w.gap then
        .ok (Cache.store g mid w.matched (v.bid, v.ask))
      else .ok fallback
  else .ok fallback

structure Outcome where
  progress : Option Progress
  action : Action

def invoke (t : Table) (side : Side) (key stop active : Nat) (g : Grid) (p : Progress)
    (native : Bool) (status deadline now : Nat) (base quote : Bool) : Except Cause Outcome :=
  let read := fun tick => totals t side key stop (blank g tick)
  if status ≠ 1 then
    if native then .ok ⟨none,none,true⟩ else .error .inactive
  else if now < deadline then
    if native then .ok ⟨none,none,false⟩ else .error .early
  else if active = 0 then .ok ⟨none,some (blank g 0,now),native⟩
  else if base = false then .error .base
  else if quote = false then .error .quote
  else if p.tick ≤ g.upper then
    match t.first with
    | none => .error .first
    | some first => (pass read g (stop - first) 2 0 p).bind fun q => .ok ⟨some q,none,false⟩
  else (settle read g p.best).bind fun e => .ok ⟨none,some (e,now),native⟩"""


def check(source: str, model: str) -> None:
    errors.check(source, errors.MODEL.read_text())
    table = declarations(reviewed_tokens(source))
    for name, (_, _, body) in table.items():
        found = tuple(f for f in FIELDS for a, b in zip(body, body[1:]) if a == f and b == "=")
        if found != tuple(WRITERS.get(name, ())):
            raise ValueError(f"unexpected write to the sweep fields in {name}")
    code = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    _, start, rest = code.partition("\nnamespace Projection\n")
    inner, end, after = rest.partition("\nend Projection\n")
    if not start or not end or "namespace Projection" in after:
        raise ValueError("review the AuctionResume projection")
    if totals.definitions(inner) != EQUATIONS:
        raise ValueError("review changed AuctionResume projection")


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text())
    print("Epoch auction resumable search, frozen book and close outcomes match AuctionResume")
