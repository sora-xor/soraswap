# SPDX-License-Identifier: Apache-2.0
"""Check which signed values can reach the DLMM fee and bin-price divisions.

Assume well-typed Kotodama, a successful constructor and atomic calls.
Inspect every reference to the three scalar slots, including reads. This
also catches compound writes and new uses outside known function bodies.
"""
from collections import Counter

import check_bin_cache as cache
import check_liquidity as liquidity
from check_asset_access import declarations
from check_bin_price import POOL
from contract_projection import reviewed_tokens
from verify_contract_proofs import permission_tokens as tokens


# One occurrence per read or write. The tick compares both slots before
# assigning the ceiling to the live fee. Declarations are counted separately.
USES = {
    "FeePips": ("hajimari", "native_range_governor_tick", "native_range_governor_tick",
                "composition_fee", "swap_plan", "mirror_state", "pool_config"),
    "RangeGovernorMaxFeePips": ("hajimari", "configure_range_governor", "native_range_governor_tick",
                               "native_range_governor_tick", "range_governor_state"),
    "BinStep": ("hajimari", "validate_configured_bin", "ensure_bin_indexed", "mirror_state", "pool_config"),
    "fee_multiplier": ("fee_adjusted_amount", "swap_plan"),
    "fee_adjusted_amount": ("swap_output_from_gross", "swap_plan"),
    "swap_output_from_gross": ("swap_plan",),
    "bin_price": ("hajimari", "validate_configured_bin", "ensure_bin_indexed"),
}


def unique(words, fragment):
    part = tokens(fragment)
    hits = [i for i, word in enumerate(words) if word == part[0] and words[i:i+len(part)] == part]
    if len(hits) != 1:
        raise ValueError(f"review DLMM fee history near {fragment.strip().splitlines()[0]}")
    return hits[0]


def initialization(words, body):
    unique(words, """hajimari(AssetDefinitionId base_asset, AssetDefinitionId quote_asset,
        AccountId vault_account, AccountId launchpad_executor, int fee_pips, int bin_step,
        int active_bin, int impact_cap_bps, quantity min_reserve_base, quantity min_reserve_quote,
        int max_bins_per_swap, quantity bin_liquidity_cap,) {""")
    # There is an unrelated optional liquidity-cap branch between the guards
    # and assignments. Each reviewed statement must be unconditional.
    last = -1
    for statement in (
        "assert_valid_fee(fee_pips);",
        "assert_valid_bin_step(bin_step);",
        "InitialPrice = bin_price(bin_id: active_bin, bin_step: bin_step);",
        "FeePips = fee_pips;",
        "BinStep = bin_step;",
        "RangeGovernorMaxFeePips = fee_pips;",
    ):
        i = unique(body, statement)
        before = body[:i]
        if (i <= last or (i and body[i-1] not in (";", "}")) or "return" in before
                or before.count("{") != before.count("}") or before.count("(") != before.count(")")):
            raise ValueError(f"conditional or out-of-order pool initialization at {statement}")
        last = i
    # Two uses of bin_step occur in the initial price's named argument.
    if body.count("fee_pips") != 3 or body.count("bin_step") != 4:
        raise ValueError("unexpected use of a checked constructor argument")


def check(source: str):
    words = reviewed_tokens(source)
    table = declarations(words)
    if words[:3] != ["seiyaku", "DlmmPool", "{"] or "hajimari" not in table or "kaizen" in table:
        raise ValueError("expected a DLMM pool with one constructor and no upgrade entry")
    for name, owners in USES.items():
        actual = Counter(fn for fn, (_, _, body) in table.items() for word in body if word == name)
        if actual != Counter(owners) or words.count(name) != 1 + len(owners):
            raise ValueError(f"unreviewed use of {name} in the DLMM pool")
    for slot in ("FeePips", "RangeGovernorMaxFeePips", "BinStep"):
        unique(words, f"state int {slot};")
    initialization(words, table["hajimari"][2])

    unique(words, """kotoage fn configure_range_governor(int cadence_slots, int max_fee_pips,
        int target_active_bin, int max_active_bin_drift, int enabled,) authorize(Admin) {
        assert_pool_owner();
        require(cadence_slots >= 0, DlmmPoolError::InvalidCadence);
        assert_valid_fee(max_fee_pips);
        validate_configured_bin(target_active_bin);
        require(max_active_bin_drift >= 0, DlmmPoolError::InvalidDrift);
        require(enabled == 0 || enabled == 1, DlmmPoolError::InvalidEnabled);
        RangeGovernorCadenceSlots = cadence_slots;
        RangeGovernorMaxFeePips = max_fee_pips;
        RangeGovernorTargetActiveBin = target_active_bin;
        RangeGovernorMaxActiveBinDrift = max_active_bin_drift;
        RangeGovernorEnabled = enabled;
        RangeGovernorNextSlot = context::block_height() + cadence_slots;
        ledger::trigger::set_enabled(
            trigger: Name::parse("soraswap_range_governor_tick"), enabled: enabled == 1,);
    }""")

    # Close the helper call graph. A new direct caller could otherwise pass
    # a fee unrelated to the checked swap_plan snapshot.
    for signature in (
        "fn assert_valid_fee(int _ fee_pips) {",
        "fn assert_valid_bin_step(int _ bin_step) {",
        "fn fee_multiplier(int _ fee_pips) -> decimal {",
        "fn fee_adjusted_amount(quantity amount_in, int fee_pips) -> quantity {",
        """fn swap_output_from_gross(quantity gross, int fee_pips, decimal price,
            int output_scale, int base_input,) -> quantity {""",
        "fn bin_price(int bin_id, int bin_step) -> decimal {",
        """fn validate_configured_bin(int _ id) {
            if !BinPrice.contains(id) { bin_price(bin_id: id, bin_step: BinStep); }
        }""",
    ):
        name = tokens(signature)[1]
        if name not in table or table[name][0] != "private":
            raise ValueError(f"unexpected public DLMM fee or price helper {name}")
        unique(words, signature)

    for name, fragment in (
        ("mirror_state", "return (PoolInitialized, ActiveBin, FeePips, BinStep, reserve_base,"),
        ("pool_config", "return (BaseAsset, QuoteAsset, VaultAccount, FeePips, BinStep, ActiveBin);"),
        ("range_governor_state", """return (RangeGovernorEnabled, RangeGovernorCadenceSlots,
            RangeGovernorNextSlot, RangeGovernorMaxFeePips, RangeGovernorTargetActiveBin,"""),
    ):
        if table[name][:2] != ("view", "anyone"):
            raise ValueError(f"unexpected DLMM configuration view {name}")
        unique(table[name][2], fragment)

    # Cache checks the index insertion and bin-price projection, and calls
    # the governor and swap checkers for the clamp, validation and exact
    # multiplier arguments. Liquidity checks the composition charge divisor.
    cache.check(source, cache.MODEL.read_text())
    liquidity.check(source, liquidity.MODEL.read_text())


if __name__ == "__main__":
    check(POOL.read_text())
    print("Checked DLMM fee, governor ceiling and bin step writers and division inputs")
