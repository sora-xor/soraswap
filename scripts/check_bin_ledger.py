"""Project DLMM position and supply assignments into the per-bin Lean proof."""
from __future__ import annotations

from contract_projection import reviewed_tokens
from verify_contract_proofs import ROOT, permission_tokens as tokens

POOL = ROOT / "contracts/dlmm/dlmm_pool.ko"
MODEL = ROOT / "formal/SoraSwap/BinLedger.lean"


def extract(source: str) -> str:
    words = reviewed_tokens(source)

    def unique(scope, fragment):
        part = tokens(fragment)
        matches = [i for i, t in enumerate(scope) if t == part[0] and scope[i:i+len(part)] == part]
        if len(matches) != 1:
            raise ValueError(f"missing or repeated DLMM fragment {fragment}")
        return matches[0]

    def body(name):
        header = "hajimari(" if name == "hajimari" else f"fn {name} ("
        start = words.index("{", unique(words, header))
        depth = 0
        for i in range(start, len(words)):
            depth += int(words[i] == "{") - int(words[i] == "}")
            if not depth:
                return words[start:i+1]
        raise ValueError(f"unclosed DLMM function {name}")

    def statement(scope, fragment):
        at = unique(scope, fragment)
        prior = scope[:at]
        if prior[-1] not in (";", "}", "{") or prior.count("{") - prior.count("}") != 1:
            raise ValueError(f"conditional DLMM statement {fragment}")
        return at

    # Count all references, including declarations and read sites. Refuse
    # unreviewed uses via state handles and alternative update spellings.
    for name, count in (("BinShareSupply", 4), ("Positions", 11), ("add_position_liquidity_impl", 4)):
        if words.count(name) != count:
            raise ValueError(f"unreviewed DLMM use of {name}")
    # Pin the origin of the projected values. A different return path in
    # these helpers can change shares without changing either assignment.
    for fragment in (
        "state StateMap<int, quantity> BinShareSupply;",
        "state StateMap<Name, Position> Positions;",
        "fn zero_quantity() -> quantity { let quantity zero = 0; return zero; }",
        "fn zero_decimal() -> decimal { let decimal zero = 0; return zero; }",
        """fn bin_share_supply_value(int _ bin_id) -> quantity {
            return BinShareSupply.get(bin_id).unwrap_or(zero_quantity());
        }""",
        """fn empty_position(AccountId _ owner, int _ bin) -> Position {
            return Position { owner: owner, bin: bin, shares: zero_quantity(),
                debt_base: zero_decimal(), debt_quote: zero_decimal(),
                credit_base: zero_quantity(), credit_quote: zero_quantity() };
        }""",
        """fn settled(Position _ position) -> Position {
            var p = position;
            let gb = fees_base(p.bin).1;
            let gq = fees_quote(p.bin).1;
            p.credit_base = p.credit_base + p.shares.mul_div_round(multiplier: gb - p.debt_base,
                divisor: 1.0, scale: 28, mode: Rounding::floor);
            p.credit_quote = p.credit_quote + p.shares.mul_div_round(multiplier: gq - p.debt_quote,
                divisor: 1.0, scale: 28, mode: Rounding::floor);
            p.debt_base = gb;
            p.debt_quote = gq;
            return p;
        }""",
    ):
        unique(words, fragment)
    init = body("hajimari")
    slot = statement(init,
                     "Positions[launchpad_position_id()] = empty_position(launchpad_executor, active_bin);")
    if "return" in init[:slot]:
        raise ValueError("bypassable DLMM launchpad position initialization")
    for name in ("add_position_liquidity", "seed_bin"):
        statement(body(name), """require(position_id != launchpad_position_id(), DlmmPoolError::PositionOwnerMismatch);
            return add_position_liquidity_impl(position_id: position_id,
                provider: context::authority(), bin_id: bin_id,""")
    statement(body("seed_launchpad_liquidity"), """require(
        context::authority() == LaunchpadExecutorAccount, DlmmPoolError::LaunchpadExecutorMismatch,);
        require(amount_in > zero_quantity() && min_out > zero_quantity(), DlmmPoolError::ZeroLiquidity,);
        return add_position_liquidity_impl(position_id: launchpad_position_id(),
            provider: LaunchpadExecutorAccount, bin_id: InitializationBin,""")
    add = body("add_position_liquidity_impl")
    remove = body("remove_position_liquidity")
    claim = body("collect_position_fees")
    mirror = body("mirror_position")
    unique(mirror, "Positions.contains(position_id)")
    unique(mirror, "Positions.get(position_id).unwrap_or(empty_position(context::authority(), ActiveBin))")
    unique(body("quote_position_fees"), "settled(Positions.get(position_id).expect(DlmmPoolError::PositionNotFound))")
    deposit = body("deposit_terms")
    positive = statement(deposit, "require(minted > zero_quantity(), DlmmPoolError::ZeroLiquidity);")
    result = statement(deposit, "return (minted, fb, fq);")
    if deposit.count("return") != 1 or positive >= result or deposit[positive:result].count("minted") != 1:
        raise ValueError("unchecked DLMM share issuance")
    statement(add, """let terms = deposit_terms(bin_id, base_amount, quote_amount);
        let minted = terms.0;
        credit_bin_fee(bin_id, terms.1, 1);
        credit_bin_fee(bin_id, terms.2, 0);
        require(minted >= min_shares_out, DlmmPoolError::InsufficientSharesOut);
        var p = Positions.get(position_id).unwrap_or(empty_position(provider, bin_id));
        require(p.owner == provider, DlmmPoolError::PositionOwnerMismatch);
        require(p.bin == bin_id, DlmmPoolError::PositionBinMismatch);
        p = settled(p);""")
    for scope in (remove, claim):
        statement(scope, """let recipient = context::authority();
            var p = settled(Positions.get(position_id).expect(DlmmPoolError::PositionNotFound));
            require(recipient == p.owner, DlmmPoolError::UnexpectedRecipient);
            let bin_id = p.bin;""")
    statement(remove, """let owned_shares = p.shares;
        let supply = bin_share_supply_value(bin_id);
        require(shares > zero_quantity(), DlmmPoolError::InvalidShares);
        require(shares <= owned_shares, DlmmPoolError::InsufficientPositionShares);
        require(shares <= supply, DlmmPoolError::BinIndexCorrupt);""")
    # A settlement may update debts and credits but never the identity or
    # share count. The selected slot must be written after the local edit.
    for scope, replacements, uses in (
        (add, 2, 3), (remove, 1, 3), (claim, 1, 0)
    ):
        if (sum(scope[i:i+2] == ["p", "="] for i in range(len(scope))) != replacements
                or sum(scope[i:i+3] == ["p", ".", "shares"] for i in range(len(scope))) != uses
                or any(scope[i:i+3] in ([".", "owner", "="], [".", "bin", "="])
                       for i in range(len(scope)))):
            raise ValueError("changed local DLMM position update")

    for scope in (add, remove, claim):
        write = statement(scope, "Positions[position_id] = p;")
        if scope is not claim:
            issue = statement(scope, "BinShareSupply[bin_id] =")
            edit = statement(scope, "p.shares =")
            if edit >= write or "return" in scope[:max(write, issue)]:
                raise ValueError("missing or bypassable DLMM position change")

    out = ["namespace Updates", ""]

    def assignment(scope, lhs, fn, original, param, amount):
        head = lhs + " ="
        first = unique(scope, head) + len(tokens(head))
        end = scope.index(";", first)
        expr = scope[first:end]
        operators = [i for i, t in enumerate(expr) if t in ("+", "-")]
        if len(operators) != 1:
            raise ValueError(f"unreviewed expression for {fn}")
        op = operators[0]
        # Never conflate a new local binding with the map read or position
        # field, even when the name denotes the same value in another path.
        names = {original: param, amount: amount}

        def term(part):
            match = [name for source, name in names.items() if tokens(source) == part]
            if not match:
                raise ValueError(f"unreviewed operand for {fn}")
            return match[0]

        out.append(f"def {fn} ({param} {amount} : Nat) := {term(expr[:op])} {expr[op]} {term(expr[op+1:])}")

    assignment(add, "BinShareSupply[bin_id]", "issue", "bin_share_supply_value(bin_id)", "total", "minted")
    assignment(add, "p.shares", "increase", "p.shares", "owned", "minted")
    assignment(remove, "BinShareSupply[bin_id]", "retire", "supply", "total", "shares")
    assignment(remove, "p.shares", "decrease", "owned_shares", "owned", "shares")
    out.extend(["", "end Updates"])
    return "\n".join(out)


def check(source: str, lean: str):
    section = extract(source)
    if lean.count("namespace Updates") != 1 or section not in lean:
        raise ValueError("DLMM share assignments changed, review the Lean projection")


if __name__ == "__main__":
    check(POOL.read_text(), MODEL.read_text())
    print("DLMM position and bin supply assignments match the Lean projection")
