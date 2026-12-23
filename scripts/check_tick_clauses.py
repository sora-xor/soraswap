#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Translate the linked native_twamm_tick postconditions consumed by the public proof."""
from pathlib import Path
from textwrap import fill

import check_tick_postconditions as tick
import lean_postcondition
from proof_clauses import annotations

MODEL = tick.ROOT / "formal/SoraSwap/TickClauses.lean"
HEADER = """\
/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Ledger

/-!
Generated from the linked native_twamm_tick postconditions by
scripts/check_tick_clauses.py. Use a common finite indexing covering
the support of all order maps. Missing numeric entries read as zero.
Balances and quantities are signed integers in units of 10⁻²⁸.
-/
namespace SoraSwap.TickPublic
open Ledger (Asset)

def total {m : Nat} (f : Fin m → Int) := ((List.finRange m).map f).sum

structure View (n m : Nat) where
  initialized : Int
  withdrawal : Int
  enabled : Int
  last : Int
  cadence : Int
  active : Int
  processed : Int
  input : Fin m → Int
  output : Fin m → Int
  remaining : Fin m → Int
  minimum : Fin m → Int
  placed : Fin m → Int
  claimed : Fin m → Int
  side : Fin m → Int
  owner : Fin m → Option (Fin n)
  balance : Asset → Fin n → Int
  supply : Asset → Int

structure Tick {n m : Nat} (s t : View n m) (actor : Fin n) (height : Int) : Prop where"""
NAMES = "slot count supplies quiet early empty totals bound orders filled progress terms".split()
MAPS = {"TwammOrderExecutedIn": "input", "TwammOrderExecutedOut": "output",
        "TwammOrderRemainingIn": "remaining", "TwammOrderMinTotalOut": "minimum",
        "TwammOrderTotalIn": "placed", "TwammOrderClaimedOut": "claimed",
        "TwammOrderInputIsBase": "side"}


class Formula(lean_postcondition.Formula):
    operators = {**lean_postcondition.OPS, "<": (3, "<")}
    numbers = {"0", "1", "64"}
    fields = {"HookManagerInitialized": "initialized", "HookManagerWithdrawalOnly": "withdrawal",
              "TwammTriggerEnabled": "enabled", "TwammLastTickSlot": "last",
              "TwammCadenceSlots": "cadence", "TwammActiveOrderCount": "active",
              "TwammLastTickProcessed": "processed"}

    def binders(self):
        if self.next() == "Name":
            self.take("Name", "key")
            return [("key", "Fin m")]
        return super().binders()

    def atom(self, state: str, bound: frozenset[str]) -> str:
        name = self.next()
        if name == "!":
            self.take("!", "(")
            term = self.expression(state, bound)
            self.take(")")
            return f"(¬ {term})"
        if name == "context":
            self.take("context", "::", "block_height", "(", ")")
            return "height"
        if name == "sum":
            self.take("sum", "(")
            counter = self.next()
            if counter not in MAPS:
                raise ValueError("unknown TWAMM total")
            self.take(counter, ")")
            return f"total {state}.{MAPS[counter]}"
        if "key" in bound and name in MAPS:
            self.take(name, ".", "get", "(", "key", ")", ".", "unwrap_or", "(", "0", ")")
            return f"{state}.{MAPS[name]} key"
        if "key" in bound and name == "TwammOrderOwner":
            self.take(name, ".")
            if self.next() == "contains":
                self.take("contains", "(", "key", ")")
                return f"({state}.owner key).isSome"
            self.take("get", "(", "key", ")", ".", "unwrap_or", "(",
                      "context", "::", "authority", "(", ")", ")")
            return f"({state}.owner key).getD actor"
        return super().atom(state, bound)


def translate(source: str) -> str:
    claims = [clause for clause in annotations(source).values()
              if clause.owner == tick.TICK and clause.kind == "ensures"]
    lines = [HEADER]
    for field, clause in zip(NAMES, claims, strict=True):
        value = Formula(clause.body).read()
        lines.append(fill(f"  {field} : {value}", width=100, subsequent_indent="    ",
                          break_on_hyphens=False, break_long_words=False))
    return "\n".join(lines) + "\n\nend SoraSwap.TickPublic\n"


def check(source: str, model: str) -> None:
    if translate(source) != model:
        raise ValueError("review linked TWAMM postconditions against TickClauses.lean")


if __name__ == "__main__":
    check(tick.annotated((tick.ROOT / tick.HOOK).read_text()), MODEL.read_text())
    print("Checked linked TWAMM tick postconditions against Lean")
