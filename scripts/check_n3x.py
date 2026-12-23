"""Extract the N3X target test into Lean, accepting just the reviewed Ko subset."""
from __future__ import annotations

import ast
import re

from verify_contract_proofs import ROOT, permission_tokens as tokens

HUB = ROOT / "contracts/n3x/n3x_hub.ko"
MODEL = ROOT / "formal/SoraSwap/N3x.lean"


def expression(parts, names):
    """Only addition, multiplication, absolute difference and single comparisons."""
    if any(name in {"abs", "max"} and parts[max(i - 2, 0):i] != ["math", "::"]
           for i, name in enumerate(parts)):
        raise ValueError("unexpected unqualified math function")
    source = " ".join(parts).replace("math :: abs", "abs").replace("math :: max", "max")

    def emit(e):
        if isinstance(e, ast.Name) and e.id in names:
            return names[e.id]
        if isinstance(e, ast.Constant) and type(e.value) is int and e.value >= 0:
            return str(e.value)
        if isinstance(e, ast.BinOp) and isinstance(e.op, (ast.Add, ast.Mult)):
            op = "+" if isinstance(e.op, ast.Add) else "*"
            return f"({emit(e.left)} {op} {emit(e.right)})"
        if isinstance(e, ast.Compare) and len(e.ops) == 1 and isinstance(e.ops[0], (ast.Eq, ast.LtE)):
            op = "=" if isinstance(e.ops[0], ast.Eq) else "≤"
            return f"{emit(e.left)} {op} {emit(e.comparators[0])}"
        if isinstance(e, ast.Call) and not e.keywords and isinstance(e.func, ast.Name):
            name = e.func.id
            if name == "abs" and len(e.args) == 1:
                diff = e.args[0]
                if isinstance(diff, ast.BinOp) and isinstance(diff.op, ast.Sub):
                    return f"((↑{emit(diff.left)} : Int) - ↑{emit(diff.right)}).natAbs"
            signature = {"weight_units": ("units28", 1), "max": ("max", 2),
                         "target_gap": ("target_gap", 3),
                         "largest_target_gap": ("largest_target_gap target", 3)}
            if name in signature and len(e.args) == signature[name][1]:
                return f"({signature[name][0]} {' '.join(map(emit, e.args))})"
        raise ValueError(f"unreviewed N3X expression {source}")

    try:
        return emit(ast.parse(source, mode="eval").body)
    except SyntaxError as exc:
        raise ValueError("invalid N3X target expression") from exc


def extract(source: str) -> str:
    words = tokens(source)

    def locate(fragment):
        needle = tokens(fragment)
        indices = [i for i, word in enumerate(words) if word == needle[0]
                   and words[i:i + len(needle)] == needle]
        if len(indices) != 1:
            raise ValueError(f"missing or repeated N3X source fragment {fragment}")
        return indices[0] + len(needle)

    n = locate("const quantity MAX_BASKET_TOTAL =")
    if not re.fullmatch(r"[0-9]+(?:_[0-9]+)*", words[n]) or words[n + 1] != ";":
        raise ValueError("unexpected basket limit")
    cap = int(words[n].replace("_", ""))
    locate("""fn weight_units(quantity _ amount) -> int {
        return decimal::to_int_exact(decimal::from_quantity(value: amount)
            * 10000000000000000000000000000,);
    }""")
    # Only the finest-unit conversion is treated as the identity.
    out = ["namespace Extracted", "", f"def limit : Nat := {cap} * 10^28",
           "def units28 (amount : Nat) := amount"]

    def translate(fn, params, kind, env, context, result, bindings, branches=0):
        args = ", ".join(f"{kind} _ {name}" for name in params)
        start = locate(f"fn {fn}({args}) -> {result} {{")
        body = words[start:]
        names = {**env, **{p: p for p in params}}
        ty = "Prop" if result == "bool" else "Nat"
        out.extend(["", f"def {fn} {context}({' '.join(params)} : Nat) : {ty} :="])

        def require(pattern):
            seq = tokens(pattern)
            if body[:len(seq)] != seq:
                raise ValueError(f"unexpected N3X statement in {fn}, expected {pattern}")
            del body[:len(seq)]

        def through(end):
            k = body.index(end)
            term = expression(body[:k], names)
            del body[:k + 1]
            return term

        for name in bindings:
            require(f"let {name} =")
            out.append(f"  let {name} := {through(';')}")
            names[name] = name
        for _ in range(branches):
            require("if")
            cond = through("{")
            require("return")
            val = through(";")
            require("}")
            out.append(f"  if {cond} then {val} else")
        require("return")
        out.append(f"  {through(';')}")
        require("}")

    translate("target_gap", ["units", "total", "target_bps"], "int", {}, "", "int", [])
    targets = {"TargetUsdtBps": "target.a", "TargetUsdcBps": "target.b", "TargetKusdBps": "target.c"}
    translate("largest_target_gap", ["usdt", "usdc", "kusd"], "int", targets,
              "(target : Target) ", "int", ["total"])
    env = {"BasketUsdt": "s.a.basket", "BasketUsdc": "s.b.basket", "BasketKusd": "s.c.basket",
           "TargetToleranceBps": "tol", "true": "True", "false": "False"}
    translate("deposit_on_target", ["net_usdt", "net_usdc", "net_kusd"], "quantity", env,
              "(s : State) (target : Target) (tol : Nat) ", "bool",
              ["usdt_before", "usdc_before", "kusd_before", "total_before", "usdt_after",
               "usdc_after", "kusd_after", "total_after", "gap_after"], 2)
    out.extend(["", "end Extracted"])
    return "\n".join(out)


def check(source: str, lean: str):
    section = extract(source)
    if lean.count("namespace Extracted") != 1 or section not in lean:
        raise ValueError("N3X target test changed, review the Lean extraction")


if __name__ == "__main__":
    check(HUB.read_text(), MODEL.read_text())
    print("N3X target calculation and basket limit match the Lean projection")
