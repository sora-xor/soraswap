# Account and asset map reads

[`MapRead.value_evidence`](SoraSwap/MapRead.lean) relates a successful lookup to a
specific operand of a bound ledger write. It recovers a frame in the original
contract context, a rule in the [generated table](SoraSwap/AssetMaps.lean), the
key with its type and origin, and evidence for the resolved ledger index or
asset. [`AssetFrame.located`](SoraSwap/AssetFrame.lean) gives the forwarding
steps from that frame to the write.
[`AssetPrincipal.Bound.mapped`](SoraSwap/AssetPrincipal.lean) supplies the
successful lookup and equality with the operation slot for any mapped principal
in a checked operation. The enclosing approval proof must validate the ticket.

## What is covered

The current projection has 72 operand occurrences across 42 entrypoints and 12
contracts, counting each static writer call path once. Five selectors occur on
two paths each. The kernel checks that the 67 distinct selectors have unique
triples of public root, evaluating function and operand expression.

| Key origin | Account slots | Asset slots |
| --- | ---: | ---: |
| Decoded ticket argument | 29 | 29 |
| Name map indexed by a decoded ticket argument | 4 | 6 |
| Observed event or loop value | 3 | 1 |
| Total | 36 | 36 |

For the first 68 slots, `argument_declared` and `key_source` tie the initial
key to a signature parameter, its exact argument string and a successful typed
parse. The surrounding ticket validation links that string to the approved
request. For example, `vaults.manager.claim_redeem` first looks up
`RequestVault[request_id]`. An observed absence uses `request_id` itself.
The resulting name indexes `VaultCustodyAccount` and `VaultUnderlyingAsset`.
The other indirect selectors use `AccountMarket`, `RedemptionMarket` or
`AllocationSale`. The last one defaults to the literal name `missing`.

The two escrow slots in `native_by_call_settle` use `trigger.escrow_id`.
The owner payments in `run_liquidation_pass` and `native_lifecycle_tick` use
`scan.position_id`. The observation function receives the ticket, address,
label and zero-based operation position in the transaction. Multiple payments
in a liquidation pass can therefore use different keys.
The [combined audit](IMAGE_EVIDENCE.md#deriving-payment-inputs) derives
these observations from the escrow event and the liquidation scan.

## Absence and failure

| Observation at the address, map and typed key | Consequence |
| --- | --- |
| `none` | No evidence for this read. Reject the operand. |
| `some none` | The entry is absent. Follow only the declared fallback. |
| `some (some v)` | Use this value. A wrong type or failed identifier resolution rejects the operand. |

The rules require a present primary entry for 36 slots. The other 36 specify
a scalar state fallback for 16 slots, the request authority for 11, and an
alternate asset map followed by a literal for 9. `load_iff` and `default_iff`
require evidence of absence before using a default. A missing observation for
an indirect or alternate map also fails. The public `value` function returns
`some none` when a recognized operand fails. Its outer `none` is reserved for
operands outside this projection.

## Assumptions and checks

[`asset_maps.py`](../scripts/asset_maps.py) uses the contract snapshot, typed
entry signatures, writer graph and the [operand parser](../scripts/asset_bindings.py).
It checks map declarations, simple read expressions, selected accessor bodies
and signatures, lexical scope, and forwarding to the signed parameter or
observed key. It rejects unreviewed incoming imports into these map readers.
The Python source projection and the mapping from contract identifiers to
ledger indices remain trusted inputs.

The proof assumes that the supplied state and event observations are authentic
at the corresponding reads. A single resolution supplies one result per
address, map and typed key. If two reads of the same entry see different
values, this representation cannot justify both. The proof neither fetches
chain evidence nor derives event contents, scan order, branch reachability,
state transitions or compilation correctness. A fallback may be unreachable
when another guard fails. These results concern identifier selection and leave
amounts and authorization to their separate checks.

From the repository root, run

```sh
python3 -B scripts/asset_maps.py
python3 -B tests/test_asset_maps.py
(cd formal && LEAN_NUM_THREADS=2 lake build SoraSwap.MapExamples)
```

The [mutation tests](../tests/test_asset_maps.py) include swapping a local
map read without changing the write or call graph. The [kernel examples](SoraSwap/MapExamples.lean)
exercise typed lookup, missing observations, alternate and scalar defaults,
authority fallback and position-dependent event and scan keys using synthetic
inputs. After reviewing intended source changes, regenerate the table with
`python3 -B scripts/asset_maps.py --write` and inspect its diff.
