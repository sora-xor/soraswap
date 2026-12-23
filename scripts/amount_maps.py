#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Project typed map lookups, checked differences and TWAMM slice amounts."""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass

import asset_bindings as ab
import asset_maps
from verify_contract_proofs import ROOT, Snapshot, permission_tokens

OUTPUT = ROOT / "formal/SoraSwap/AmountMaps.lean"
# Only these immutable locals have reviewed map-backed amount expressions.
# The public roots, incoming argument bindings and use sites come from source.
LOCALS = {
    "batch_amm.epoch_auction.cancel_order": {"amount"},
    "cover.policy_manager.pay_claim": {"payout"},
    "dlmm_hooks.hook_manager.close_twamm_order": {"refund"},
    "dlmm_hooks.hook_manager.claim_twamm": {"amount"},
    "dlmm_hooks.hook_manager.native_twamm_tick": {"amount_in"},
    "escrow.conditional_escrow.accept_impl": {"amount"},
    "escrow.conditional_escrow.cancel_escrow": {"amount"},
    "escrow.conditional_escrow.refund_expired": {"amount"},
    "intents.settlement_router.cancel_intent": {"amount_in"},
    "launchpad.sale_factory.activate_seed": {"base_amount", "quote_amount", "proceeds"},
    "launchpad.sale_factory.refund_allocation": {"amount"},
    "operators.registry.claim_fees": {"amount"},
    "operators.registry.withdraw_bond": {"amount"},
    "options.factory.refund_writer": {"free"},
    "referral.registry.claim": {"amount"},
    "rwa.market.cancel_redemption": {"shares"},
    "rwa.market.settle_redemption": {"payout", "shares"},
    "vaults.manager.claim_redeem": {"shares"},
}
OWNERS = {name.rsplit(".", 1)[0] for name in LOCALS}


@dataclass(frozen=True)
class Rule:
    root: str
    writer: str
    expression: str
    key: str
    key_kind: str
    state: str
    operation: str

    def lean(self):
        return (f'  ⟨"{self.root}", "{self.writer}", "{self.expression}",\n'
                f'    {self.key}, .{self.key_kind}, "{self.state}", {self.operation}⟩')


class Projection(asset_maps.Projection):
    def __init__(self, snapshot, nodes):
        super().__init__(snapshot, nodes, owners=OWNERS)

    def local(self, writer, name, use):
        expr, pos, branch = self.scoped(writer, name, use)
        if branch:
            raise ValueError(f"{writer}.{name}: conditional amount binding")
        return expr, pos

    def zero(self, owner):
        self.require_helper(owner, "zero_quantity", "let quantity zero = 0; return zero;", "quantity")

    def lookup(self, owner, expr):
        if expr == "order_amount_value(order_id)":
            expr = "OrderAmount.get(order_id).unwrap_or(zero_quantity())"
            self.require_helper(owner, "order_amount_value", f"return {expr};", "quantity", "Name order_id")
        elif expr == "series_free_collateral(series_id:series_id)":
            expr = "OptFactorySeriesFreeCollateral.get(series_id).unwrap_or(zero_quantity())"
            self.require_helper(owner, "series_free_collateral", f"return {expr};", "quantity", "int series_id")
        read = asset_maps.GET.fullmatch(expr)
        if not read:
            raise ValueError(f"{owner}: unsupported amount lookup {expr}")
        state, key, suffix = read.groups()
        key_type, value_type = self.maps.get((owner, state), ("", ""))
        if key_type not in ("Name", "int") or value_type != "quantity":
            raise ValueError(f"{owner}: invalid quantity map {state}")
        if suffix == ".unwrap_or(zero_quantity())":
            self.zero(owner)
            op = ".zero"
        elif suffix == ".unwrap_or(default:0)":
            op = ".zero"
        elif suffix == ".expect(RwaError::IncompleteMarketConfiguration)":
            op = ".required"
        else:
            raise ValueError(f"{owner}: unexpected amount default {suffix}")
        return state, key, key_type, op

    def slice(self, writer, expr, use):
        owner = writer.rsplit(".", 1)[0]
        if expr != "twamm_slice_amount(order_id:order_id)":
            raise ValueError(f"{writer}: unsupported slice expression")
        order, pos = self.local(writer, "order_id", use)
        slot, start = self.local(writer, "slot", pos)
        if (order != "TwammOrderBySlot.get(slot).expect(DlmmHookManagerError::SlotIndexCorrupt)"
                or slot != "(first-1+offset)%64+1" or self.local(writer, "first", start)[0] != "TwammNextSlotCursor"
                or self.maps.get((owner, "TwammOrderBySlot")) != ("int", "Name")):
            raise ValueError(f"{writer}: unexpected slice selector")
        body = self.bodies[writer]
        loop = asset_maps._one((i for i, token in enumerate(body) if token == "for"
                                and body[i:i+7] == ["for", "offset", "in", "range", "(", "64", ")"]), writer)
        opening = body.index("{", loop)
        if not opening < start < use < self.close[writer][opening]:
            raise ValueError(f"{writer}: slice key outside scan")
        masked = body.copy()
        masked[loop+1] = "_offset"
        ab._aliases(writer, ["offset"], masked)
        self.require_helper(owner, "min_quantity", "if left <= right { return left; } return right;",
                            "quantity", "quantity left, quantity right")
        left = "TwammOrderRemainingIn.get(order_id).unwrap_or(zero_quantity())"
        right = "TwammOrderSliceIn.get(order_id).unwrap_or(zero_quantity())"
        self.require_helper(owner, "twamm_slice_amount", f"return min_quantity(left:{left},right:{right},);",
                            "quantity", "Name order_id")
        state, _, kind, _ = self.lookup(owner, left)
        other, _, other_kind, _ = self.lookup(owner, right)
        if kind != "Name" or other_kind != kind:
            raise ValueError(f"{writer}: invalid slice map type")
        return Rule(writer, writer, "amount_in", '.observed "scan.twamm_slot"', "name", state,
                    f'.slice "{other}"')

    def read(self, path, text):
        root = path[0][0]
        writer, name, use, location = self.origin(path, text)
        if name not in LOCALS.get(writer, ()):
            return None
        owner = writer.rsplit(".", 1)[0]
        if any(f.rsplit(".", 1)[0] != owner for f, _, _ in location):
            raise ValueError(f"{root}: imported amount reader")
        expr, pos = self.local(writer, name, use)
        if writer == "dlmm_hooks.hook_manager.native_twamm_tick":
            return self.slice(writer, expr, pos)
        other = None
        strict = False
        if writer == "dlmm_hooks.hook_manager.claim_twamm":
            guard = permission_tokens("require(executed > claimed, DlmmHookManagerError::NothingClaimable);")
            if expr != "executed-claimed" or self.bodies[writer][pos-3-len(guard):pos-3] != guard:
                raise ValueError(f"{writer}: unexpected claim difference")
            expr = self.local(writer, "executed", pos)[0]
            other = self.local(writer, "claimed", pos)[0]
            strict = True
        if writer == "launchpad.sale_factory.activate_seed" and name == "proceeds":
            if expr != "Raised.get(sale).unwrap_or(zero_quantity())-base_amount":
                raise ValueError(f"{writer}: unexpected proceeds difference")
            expr = expr.removesuffix("-base_amount")
            other = self.local(writer, "base_amount", pos)[0]
        state, key, kind, operation = self.lookup(owner, expr)
        if other is not None:
            second, key2, kind2, op2 = self.lookup(owner, other)
            if (key2, kind2, op2) != (key, kind, ".zero") or operation != ".zero":
                raise ValueError(f"{writer}: incompatible difference operands")
            operation = f'.difference "{second}" {str(strict).lower()}'
        location = location[:-1] + ((writer, pos, location[-1][2]),)
        selector = self.key(location, key, kind, owner)
        if not selector.startswith((".signed ", ".observed ")):
            raise ValueError(f"{writer}: unexpected indirect amount key")
        return Rule(root, writer, name, selector, asset_maps.TYPES[kind], state, operation)

    def walk(self, name, stack=()):
        # Follow imports too. A factory or hook local may be evaluated before
        # the crossing and then forwarded unchanged by imported callees.
        def frame(kind, i, args):
            pos = self.positions[name, kind][i] if (name, kind) in self.positions else None
            return name, pos, dict(args)

        record = self.bindings[name]
        for i, (kind, args) in enumerate(record.writes):
            if kind != "register":
                rule = self.read(stack + (frame("write", i, ()),), dict(args)["amount"])
                if rule:
                    yield rule
        for i, (target, args) in enumerate(record.calls):
            yield from self.walk(target, stack + (frame("call", i, args),))


def rules(snapshot, nodes):
    projection = Projection(snapshot, nodes)
    rows, counts = {}, Counter()
    for root in sorted(projection.params):
        for rule in projection.walk(root):
            idx = rule.root, rule.writer, rule.expression
            if rows.setdefault(idx, rule) != rule:
                raise ValueError(f"{root}: ambiguous quantity selector")
            counts[rule.operation.split()[0]] += 1
    if counts != {".required": 2, ".zero": 27, ".difference": 3, ".slice": 4}:
        raise ValueError(f"unexpected quantity map coverage {counts}")
    return [rows[k] for k in sorted(rows)]


HEADER = """/- SPDX-License-Identifier: Apache-2.0 -/
-- Generated by python3 scripts/amount_maps.py --write. Review changes before accepting.
import SoraSwap.AssetMaps

namespace SoraSwap.AmountMaps

inductive Operation where
  | required
  | zero
  | difference (other : String) (strict : Bool)
  | slice (other : String)
  deriving DecidableEq

structure Rule where
  root : String
  writer : String
  expression : String
  key : AssetMaps.Key
  keyKind : AssetABI.Kind
  state : String
  operation : Operation
  deriving DecidableEq

def all : List Rule := [
"""


def render(rows):
    return HEADER + ",\n".join(row.lean() for row in rows) + "\n]\n\nend SoraSwap.AmountMaps\n"


def check(snapshot, nodes, *, write=False):
    result = rules(snapshot, nodes)
    data = render(result).encode()
    if write:
        OUTPUT.write_bytes(data)
    elif not OUTPUT.is_file() or OUTPUT.read_bytes() != data:
        raise ValueError("missing or stale AmountMaps.lean")
    return len(result)


if __name__ == "__main__":
    from check_asset_access import graph

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the reviewed amount selectors")
    args = parser.parse_args()
    snapshot = Snapshot.read(ROOT)
    try:
        count = check(snapshot, graph(snapshot), write=args.write)
        snapshot.verify_current(ROOT)
    except (OSError, ValueError) as err:
        parser.exit(1, f"{err}\n")
    print(f"Checked {count} amount map selectors for 36 static amount sites")
