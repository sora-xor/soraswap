# Perpetuals liquidation journals

[LiquidationPass.lean](SoraSwap/LiquidationPass.lean) models the financial
effects of one admitted market scan in
[PerpsEngine](../contracts/perps/perps_engine.ko). The two callers are
`run_liquidation_pass` and the scanning branch of `native_lifecycle_tick`.
Both callers first move the funding index to the current slot, as
[FundingAccrual](SoraSwap/FundingAccrual.lean) describes. The native tick
also scans a market that is paused, without charging funding there.

## Results

* `identities` and `removals` connect the ordered list of closed IDs to the
  dense table after the pass. Each closed ID appears once. Moving another
  ID into a vacated slot does not change the candidate sequence. A close
  can have no payment. Queuing, recovery and deferral leave funds unchanged.
* `accounted` applies the [one-position budget](SoraSwap/Liquidation.lean)
  to each candidate at its turn. Cash decreases by exactly the sum of
  keeper and owner payments. Reserved margin and open interest fall by
  the original margins and absolute sizes of the closed positions.
  Market debt replaces their previous claims with the final unpaid
  amounts. The difference between global and market debt stays fixed,
  as does the funding balance earmarked for other markets. The model
  combines the intermediate and final writes to funding owed. The
  `replace_twice` lemma proves the arithmetic for this combination.
* `leg`, `bounded` and `funded` show that every instruction is a positive
  transfer from custody, with at most eight instructions on the manual
  route and four on the native route. The ledger uses units of 10⁻²⁸.
  If the asset is registered and the host admits each operation in every
  intermediate state, the cash invariant suffices to execute the whole
  list. These hypotheses give no permission to bypass a contract guard.
* `reconcile` computes each recipient's total credit, including aliases,
  matches the closing ledger balance to book cash and preserves every
  supply and all unrelated balances. `rollback` covers rejection after
  any successful prefix. In the atomic model the active table, funding
  accounts and ledger all retain their original values.
* The generated `liquidationPass` theorem checks that both entrypoints
  have the AssetOps role and reach transfer in the extracted bundle.
  On rejection no operation from the attempted batch can witness a
  committed event. A successful batch satisfies `Settled`.

## Scope

Assume an admitted scan of at most four candidates, accurate post-accrual
positions, market association, ownership, prices and terms, representable
arithmetic, successful storage and atomic host execution. The initial
dense index, reserved margins, interest, claim coverage, vault cash and
funding balances must be consistent as specified by `Dense`, `Covered`
and the cash equation. Positive payouts require a beneficiary distinct
from custody. For a native scan no keeper account separation is needed.

The proof covers the projected active table, funding accounts and asset
ledger. It omits lifecycle scheduling, oracle authentication, intermediate
storage failures, pass counters, realized PnL and the full position maps.
[ActivePositions](SoraSwap/ActivePositions.lean) and
[Liquidation](SoraSwap/Liquidation.lean) supply the candidate and action
rules. The Python checkers pin the reviewed contract shapes and their
composition. They are part of the trusted source correspondence.
[Bytecode comparison](BYTECODE.md) passed for both public functions.
Lean accepted 87 of 87 comparison obligations for each of
`run_liquidation_pass` and `native_lifecycle_tick`. The comparison
checks correspondence to the compiled contract under the verifier's
host and resource assumptions. The connection to this accounting
projection still relies on the reviewed source shapes above.

## Reproduction

From the repository root, `make verify-lean` includes these checks. For a
focused run, build the library before extracting the actual bundle.

```sh
(cd formal && lake build)
python3 scripts/check_active_positions.py
python3 scripts/check_asset_access.py
python3 -m unittest discover -s tests -p test_liquidation_pass.py
python3 -m unittest discover -s tests -p test_asset_access.py -k liquidation
```

The synthetic cases cover a wrapped cursor, a partial scan, repeated owners,
a keeper who also receives an owner payment, recovery, deferral, a zero-cash
close and eight different failing payment positions. One case starts with
four 100-unit funding claims and just 45 units available. The first candidate
uses all 45. The final market debt is 355, with another 55 owed elsewhere.
