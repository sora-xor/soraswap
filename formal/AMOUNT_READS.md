# Amounts read from contract maps

[`AmountRead`](SoraSwap/AmountRead.lean) evaluates 36 [product amount sites](AMOUNTS.md)
across 23 public writers in 11 contracts. The [projection](../scripts/amount_maps.py)
follows every writer call path and recovers the immutable local binding where
the quantity originated. Repeated uses of the same expression in a public
root and source function share one [selector](SoraSwap/AmountMaps.lean).
There are 28 such selectors. The kernel checks that their lookup triples
are distinct.

| Source calculation | Static sites | Evidence required |
| --- | ---: | --- |
| Required quantity entry | 2 | Redemption shares or payout present at the signed ID |
| Single map with zero default | 27 | A quantity or an observed absence |
| Difference | 3 | Executed and claimed outputs, or raised and seed payment amounts |
| TWAMM slice | 4 | The order ID at the selected slot and its remaining and scheduled inputs |

Of the 36 sites, 31 use a typed key taken directly from the ticket. One
uses the name from the escrow trigger. Four use a TWAMM loop slot. The
check requires a slot from 1 through 64 and a name in `TwammOrderBySlot`.
It computes the smaller of `TwammOrderRemainingIn` and `TwammOrderSliceIn`.
These are the outer router input transfers. The nested pool computes its
debit from a swap plan and needs separate evidence.

## Exact value at each operation

`Instances.amountAt` takes the whole ticket, address, map, typed key and
zero-based operation position. It represents the value at the **source read**
for that operation. For example, a TWAMM claim reads the old claimed amount
before writing the new one and transferring the difference. A post-transfer
snapshot would give the wrong value. If a previously evaluated amount is
forwarded to both the executor and the pool, both indexed observations must
represent that earlier read.

An outer `none` is missing evidence and rejects the calculation, even if
the source uses `unwrap_or`. The observation `some none` means a confirmed
absence. Only expressions with a zero default may use that absence. A
present entry must be a quantity, even when its numerical value could also
be written as a whole number or a string. A computed zero still needs the
separate payment admission and branch checks.

[`value_evidence`](SoraSwap/AmountRead.lean) recovers the frame, generated
rule, key source, any slot indexing, and the exact read or arithmetic
relation at that position. `subtract_iff` states the result as an addition,
excluding silent truncation on underflow. A TWAMM claim also requires a
strictly positive difference. `evaluate_congr` shows that agreement of
the indexed map cells and observations for the ticket at this position
suffices for the same decision and quantity.

## Scope and reproduction

The projection checks map types, helper bodies, lexical scope and forwarding,
including calls that pass an already evaluated local into another contract.
The Python projection is trusted. Authenticating the supplied reads, tying
event data and scan order to the host, checking consistency across repeated
observations and proving the contract's branch guards remain separate
obligations. The [kernel examples](SoraSwap/AmountReadExamples.lean) use
synthetic data and exercise imported calls, missing and mistyped observations,
key spelling, repeated claims and different loop iterations.

From the repository root, run

```sh
python3 -B scripts/amount_maps.py
python3 -B tests/test_amount_maps.py
(cd formal && LEAN_NUM_THREADS=2 lake build SoraSwap.AmountReadExamples)
```

After reviewing changes to the source selection, regenerate the table with
`python3 -B scripts/amount_maps.py --write` and inspect the resulting diff.

## Evidence from physical state

The optional [state reader](STORAGE_EVIDENCE.md) binds the typed key and
state label to a scoped physical path, checks the stored record and uses
only an unambiguous GET or negative HAS before the payment. A reset after
a read can change the current state without replacing its earlier input.
A second different read of that key before payment makes this check
inconclusive and the release fails closed. The [claim example](SoraSwap/StateClaim.lean)
checks the payer, recipient, asset and amount together.
