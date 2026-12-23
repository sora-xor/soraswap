"""Bind the two reviewed bin_price token sequences to the Lean model.

Only the guards, abs_int helper and bin_price itself are covered. This checks
source drift, not compiler or VM semantics, the callers or cached prices.
"""
from __future__ import annotations

import re

from verify_contract_proofs import ROOT, permission_tokens as tokens

POOL = ROOT / "contracts/dlmm/dlmm_pool.ko"
ROUTER = ROOT / "contracts/dlmm/dlmm_router.ko"
MODEL = ROOT / "formal/SoraSwap/BinPrice.lean"


def extract(source: str, contract: str) -> dict[str, str]:
    """Accept just the reviewed Ko syntax. Repeated NUM_* slots must agree."""
    words = tokens(source)
    if (contract not in ("DlmmPool", "DlmmRouter") or words[:3] != ["seiyaku", contract, "{"]
            or words[-1] != "}" or words.count("{") != words.count("}")):
        raise ValueError(f"unexpected bin price contract {contract}")
    values = {}

    def function(signature_and_body: str):
        expected = tokens(signature_and_body.replace("ErrorType", contract + "Error"))
        name = expected[1]
        hits = [i for i, word in enumerate(words) if word == "fn" and words[i:i+2] == ["fn", name]]
        if len(hits) != 1:
            raise ValueError(f"missing or repeated {contract}.{name}")
        start = hits[0]
        prior = words[:start]
        if (prior[-1] not in (";", "}", "{") or prior.count("{") - prior.count("}") != 1
                or start + len(expected) > len(words)):
            raise ValueError(f"unexpected declaration of {contract}.{name}")
        for token, actual in zip(expected, words[start:start+len(expected)], strict=True):
            if token.startswith("NUM_"):
                if not re.fullmatch(r"[1-9](?:_?[0-9])*", actual) or len(actual) > 18:
                    raise ValueError(f"unexpected {token} in {contract}.{name}")
                n = int(actual)
                if values.setdefault(token, n) != n:
                    raise ValueError(f"inconsistent {token} in {contract}.{name}")
            elif token != actual:
                raise ValueError(f"changed {contract}.{name}: expected {token!r}, found {actual!r}")

    function("""fn abs_int(int _ value) -> int {
        if value < 0 { return 0 - value; }
        return value;
    }""")
    step = """require(bin_step > 0, ErrorType::InvalidBinStep);
              require(bin_step <= NUM_STEP, ErrorType::InvalidBinStep);"""
    if contract == "DlmmPool":
        function("fn assert_valid_bin_step(int _ bin_step) {" + step + "}")
        function("""fn assert_valid_bin_id(int _ bin_id) {
            require(bin_id >= -NUM_LOW && bin_id <= NUM_HIGH, ErrorType::InvalidBinId);
        }""")
        guards = "assert_valid_bin_id(bin_id); assert_valid_bin_step(bin_step);"
        invariant = "invariant(power <= NUM_CAP)"
    else:
        function("fn assert_valid_bin(int bin_id, int bin_step) {" + step + """
            require(bin_id >= -NUM_LOW, ErrorType::InvalidBinId);
            require(bin_id <= NUM_HIGH, ErrorType::InvalidBinId);
        }""")
        guards = "assert_valid_bin(bin_id: bin_id, bin_step: bin_step);"
        invariant = ""
    function("""fn bin_price(int bin_id, int bin_step) -> decimal {
        GUARDS
        let decimal scale = NUM_BASE;
        var factor = (scale + decimal::from_int(bin_step)) / scale;
        var n = abs_int(bin_id);
        var decimal power = 1;
        for _bit in range(NUM_FUEL) INVARIANT {
            if n == 0 { break; }
            if n % NUM_RADIX == NUM_BIT {
                power = power.mul_div_round(multiplier: factor, divisor: 1.0,
                    scale: NUM_PRECISION, mode: Rounding::floor);
                require(power <= NUM_CAP, ErrorType::InvalidBinId);
            }
            n = n / NUM_RADIX;
            if n > 0 {
                factor = factor.mul_div_round(multiplier: factor, divisor: 1.0,
                    scale: NUM_PRECISION, mode: Rounding::floor);
                require(factor <= NUM_CAP, ErrorType::InvalidBinId);
            }
        }
        let decimal one = 1;
        if bin_id < 0 {
            return one.div_round(divisor: power, scale: NUM_PRECISION, mode: Rounding::floor);
        }
        return power;
    }""".replace("GUARDS", guards).replace("INVARIANT", invariant))

    # A positive step with denominator 10^d has an exact scale-P integer
    # factor (base + step) * 10^(P-d). The VM decimal semantics are assumed.
    base, precision = values["NUM_BASE"], values["NUM_PRECISION"]
    digits = len(str(base)) - 1
    if base != 10 ** digits or digits > precision:
        raise ValueError(f"unreviewed bin price denominator in {contract}")
    bit = f"n % {values['NUM_RADIX']} = {values['NUM_BIT']}"
    half = f"n / {values['NUM_RADIX']}"
    return {
        "scale": f"def scale : Nat := 10 ^ {precision}",
        "cap": f"def cap : Nat := {values['NUM_CAP']:_} * scale",
        "factor": f"def factor (step : Nat) := ({base:_} + step) * 10 ^ {precision - digits}",
        "mul": "def mul (x y : Nat) := x * y / scale",
        "inverse": "def inverse (x : Nat) := scale * scale / x",
        "selected": f"def selected (n f p : Nat) := if {bit} then mul p f else p",
        "loop": f"""def loop : Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, n, _, p => some (p, n)
  | fuel + 1, n, f, p =>
    if n = 0 then some (p, 0)
    else
      let q := selected n f p
      if {bit} ∧ cap < q then none
      else if {half} = 0 then some (q, 0)
      else
        let g := mul f f
        if cap < g then none
        else loop fuel ({half}) g q""",
        "valid": f"""def valid (id step : Int) : Prop :=
  -{values['NUM_LOW']:_} ≤ id ∧ id ≤ {values['NUM_HIGH']:_} ∧ 0 < step ∧ step ≤ {values['NUM_STEP']:_}""",
        "price": f"""def price (id step : Int) : Option Nat :=
  if valid id step then
    (loop {values['NUM_FUEL']} id.natAbs (factor step.toNat) scale).map fun r =>
      if id < 0 then inverse r.1 else r.1
  else none""",
    }


def check(pool: str, router: str, model: str):
    # Match whole declarations. A stale copy in a comment or a substring
    # followed by a new arithmetic operation cannot satisfy this check.
    lean = re.sub(r"/-.*?-/|--[^\n]*", " ", model, flags=re.S)
    scope = re.findall(r"(?m)^[ \t]*(?:namespace|end)\b.*$", lean)
    if ('"' in lean or "/-" in lean or "-/" in lean
            or scope != ["namespace SoraSwap.BinPrice", "end SoraSwap.BinPrice"]):
        raise ValueError("unreviewed Lean bin price module layout")
    declarations = re.split(r"(?m)(?=^(?:def|private theorem|theorem|instance|set_option|end) )", lean)
    for contract, source in (("DlmmPool", pool), ("DlmmRouter", router)):
        for name, definition in extract(source, contract).items():
            matches = [d.strip() for d in declarations if re.match(rf"def\s+{name}\b", d)]
            if matches != [definition]:
                raise ValueError(f"{contract}.bin_price disagrees with Lean definition {name}")


if __name__ == "__main__":
    check(POOL.read_text(), ROUTER.read_text(), MODEL.read_text())
    print("DLMM pool and router bin price tokens match the Lean projection")
