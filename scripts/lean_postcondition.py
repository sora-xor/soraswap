# SPDX-License-Identifier: Apache-2.0
"""Parse the reviewed Kotodama postcondition fragment to parenthesized Lean propositions."""
from __future__ import annotations

OPS = {"|": (1, "∨"), "&": (2, "∧"), "==": (3, "="), "!=": (3, "≠"),
       "<=": (3, "≤"), ">=": (3, "≥"), ">": (3, ">"), "+": (4, "+"), "-": (4, "-")}


class Formula:
    """Shared operations. Each subclass supplies only its reviewed names and binders."""

    operators = OPS
    fields: dict[str, str] = {}
    inputs: dict[str, str] = {}
    numbers = {"0"}

    def symbol(self, name: str, state: str) -> str:
        raise ValueError(f"unknown postcondition term {name}")

    def binders(self) -> list[tuple[str, str]]:
        if self.next() == "AccountId":
            self.take("AccountId", "who")
            names = [("who", "Fin n")]
            if self.next() == ",":
                self.take(",", "AssetDefinitionId", "coin")
                names.append(("coin", "Asset"))
            return names
        self.take("AssetDefinitionId", "coin")
        return [("coin", "Asset")]

    def __init__(self, words: tuple[str, ...]):
        self.words = words
        self.i = 0

    def next(self):
        return self.words[self.i] if self.i < len(self.words) else None

    def take(self, *expected):
        for word in expected:
            if self.next() != word:
                raise ValueError(f"postcondition expected {word}, found {self.next()}")
            self.i += 1

    def atom(self, state: str, bound: frozenset[str]) -> str:
        name = self.next()
        if name is None:
            raise ValueError("truncated postcondition")
        self.i += 1
        if name in self.fields:
            return state + "." + self.fields[name]
        if name in self.inputs:
            return self.inputs[name]
        if name in bound or name in self.numbers:
            return name
        if name == "ledger":
            self.take("::", "asset", "::")
            account = ""
            if self.next() == "balance":
                self.take("balance", "(", "account", ":")
                account = self.atom(state, bound)
                self.take(",")
            else:
                self.take("total_supply", "(")
            self.take("asset_definition", ":")
            asset = self.atom(state, bound)
            self.take(")")
            if account:
                return f"{state}.balance {asset} {account}"
            return f"{state}.supply {asset}"
        if name in ("old", "("):
            if name == "old":
                self.take("(")
                state = "s"
            value = self.expression(state, bound)
            self.take(")")
            return value
        if name == "implies":
            self.take("(")
            condition = self.expression(state, bound)
            self.take(",")
            result = self.expression(state, bound)
            self.take(")")
            return f"({condition} → {result})"
        if name == "forall":
            self.take("(")
            names = self.binders()
            self.take(":")
            args = " ".join(f"({k} : {ty})" for k, ty in names)
            result = self.expression(state, bound.union(k for k, _ in names))
            self.take(")")
            return f"(∀ {args}, {result})"
        return self.symbol(name, state)

    def expression(self, state: str, bound: frozenset[str], minimum=0) -> str:
        value = self.atom(state, bound)
        while self.next() in self.operators:
            op = self.next()
            precedence, symbol = self.operators[op]
            if precedence < minimum:
                break
            self.take(op)
            if op in ("&", "|"):
                self.take(op)
            rhs = self.expression(state, bound, precedence + 1)
            value = f"({value} {symbol} {rhs})"
        if self.next() == "?" and not minimum:
            self.take("?")
            yes = self.expression(state, bound)
            self.take(":")
            no = self.expression(state, bound)
            return f"(if {value} then {yes} else {no})"
        return value

    def read(self):
        result = self.expression("t", frozenset())
        if self.next() is not None:
            raise ValueError(f"extra postcondition tokens at {self.next()}")
        return result
