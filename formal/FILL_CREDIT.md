<!-- SPDX-License-Identifier: Apache-2.0 -->
# DLMM bin fee credit

[FillCredit.lean](SoraSwap/FillCredit.lean) follows the call at word 6866
of the C10 pool to `credit_bin_fee`. The four inclusive ranges below use
word indices relative to the executable.

| Function | Words | Frame bytes |
| --- | --- | --- |
| `credit_bin_fee` | 2304–2437 | 128 |
| `bin_share_supply_value` | 1644–1698 | 48 |
| `fees_base` | 3052–3113 | 48 |
| `fees_quote` | 3114–3175 | 48 |

## What Lean checks

`trace` runs the 313-word program in a restricted interpreter. The kernel
checks 24 combinations of the fee test, direction, missing/zero/positive
supply and presence of the selected fee record. The interpreter tracks the
origin of each word. A path always uses the caller's integer key. Successful
return requires the link to word 6867, the original stack pointer, the
one-word unit result and restoration of registers 2–9 and 23–24. Stores
into the caller's frame are restricted to the result slot.

* `free` gives an empty state access log for zero fees.
* `rejected` reaches the modeled division trap after just the
  `BinShareSupply` read for a nonzero fee and missing or zero shares.
* With positive supply and nonzero fee, the next read and only write
  use `BinFeePotBase` if the input direction equals integer one, or
  `BinFeePotQuote` otherwise. The missing-record branch supplies a typed
  pair of zeros. The stored values are the old pot plus the entire fee
  and the old growth plus `floor(fee × 10^28 / shares)` in scaled units.
* `refines` recovers the private call in [FillPosting](SoraSwap/FillPosting.lean)
  at any observed key. `row` includes the prior reserve updates. For each
  posted write, `funded` uses the linked books and swap report to obtain
  positive supply and recover [SwapFees.Credited](SoraSwap/SwapFees.lean),
  including the exact retained remainder and LP funding bound.

## Boundary and checks

The symbolic interpreter assumes faithful typed numeric operations in
the representable domain, scale 28 with floor tag 2, trap mode 0, and
quantities and growth measured in units of 10⁻²⁸. It assumes faithful
integer-key path construction, state reads and writes, tuple codecs,
stable handles, fresh disjoint allocations, valid frames and sufficient
resources. The supply record agrees with both LP books. An absent fee
record represents zero pot and growth. The theorem starts at the
[posting](SoraSwap/FillPosting.lean) call ABI and assumes exclusive state
access. The division trap describes the prefix of this helper only.
Transaction rollback, faults elsewhere, full compiler and VM correctness
and deployed code identity remain outside this result.

After a local C10 build, [the checker](../scripts/check_fill_credit.py)
checks the executable digest, Lean words, 12 literals, four callable
signatures, compiler budget, source coverage and helper bodies. It checks
the getter targets at words 2333, 2352 and 2395. The supply path uses
table slot 21, the base and quote paths use 45 and 47, and their value
schema at slot 46 requires a quantity and a decimal. [The tests](../tests/test_fill_credit.py)
include kernel examples, changed selectors, arithmetic and register
mutations, and in-memory artifact changes.

```sh
(cd formal && LEAN_NUM_THREADS=2 lake build SoraSwap.FillCredit)
python3 -B scripts/check_fill_credit.py
LEAN_NUM_THREADS=2 python3 -B -m unittest discover -s tests -p 'test_fill_credit.py'
```

The script reads `artifacts/compiled/dlmm/dlmm_pool.to`. To test a
separate C10 build with its matching sidecars, use the
[selected-build command](FILL_POSTING.md#reproduction-and-limits).
