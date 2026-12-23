# Read-only calls inside an auction close

Both closing entrypoints can visit 64 prices. Each price can in turn
require 64 order reads. The price search can also ask for totals at the
midpoint. The order table and the asset scales stay fixed during this
search. Replaying the two loops together can exhaust the verifier's
source check budget before it reaches a comparison.

## What Lean checks

[PrivateCalls.compose](SoraSwap/PrivateCalls.lean) proves a composition
rule for finite callers. Each call selects a key that includes its target,
snapshot and ordered arguments. Each continuation may choose later calls
based on the entire value it receives. A finished result can include
state, output and the ordered effects. A failed call ends the execution.

The caller comparison quantifies over a success predicate and arbitrary
typed result functions. On a refusal, the caller records the failed
call's key. On an ordinary fault it records the fault. Given equality of
the two implementations of the helper on every key, the theorem derives
equality of the two complete executions. The `error_control` example
shows why erasing the identity of failed calls would lose information
even for a helper that always rejects.

[PrivateFrame](SoraSwap/PrivateFrame.lean) models word positions and the
256-register file. The link at entry is the one already installed by
the call. Given alignment, bounds and disjoint tables, publishing the
result restores every output word in order and preserves each input and
every location outside the table. The caller can rely on the result
pointer, width, stack, link, zero and preserved registers. Given those
equalities, the `continuation` theorem covers arbitrary subsequent reads,
copies, overwrites and branches on observed words. A successful checked
trace has the same result for every assignment of the unknown words.
Copying an unknown word into a saved register still blocks a read.

[AuctionPrivate](SoraSwap/AuctionPrivate.lean) instantiates these results
for the 304-byte calling frame. The three arguments begin at byte 248
and the three results at byte 272. The price sweep measures from a base
32 bytes below the stack pointer. The optional midpoint uses offsets
from the pointer itself. The `scan` and `midpoint` theorems equate both
sets of stores with the same publication operation for every word index.
The `fields` theorem gives the bid capacity, ask capacity and matched
volume in that order. For a fixed grid and snapshot, `composed` uses
[the checked order reader](SoraSwap/AuctionGrid.lean) on positive ticks,
including its nominal failures. The separate `AuctionGrid.evaluated`
theorem checks the price search for positive lower tick and spacing.

## Bytecode evidence

On source enumeration exhaustion, the Iroha verifier can try one
unambiguous private helper with a numeric tuple result. Each call must
see the entry snapshot and the same calling layout. A separate machine
checks the helper from arbitrary typed arguments and state, including
its nested calls. The caller comparisons must retain the failed call
identity and prove equality of the arguments on a matching refusal.
Each public function that uses this rule must discharge the helper
obligations and its own. The helper adds no public entrypoint.

In the local auction replay, Lean checked 48 obligations on the order
reader for each caller and 48 on each caller itself. Both `close_epoch`
and `native_epoch_auction_close` therefore passed 96 of 96 obligations.
The remaining eleven public functions contributed 528, giving 720
checked bytecode obligations alongside seven source obligations.

The Lean composition and frame theorems check mathematical models. To
establish the link to a compiled contract, run the translation validator
and its certificate replay as well. The Lean proofs do not verify the
Rust implementation, the artifact decoder, numeric host operations,
resource sufficiency or the live chain. A successful check of the helper
alone leaves the caller open. See [bytecode coverage](BYTECODE.md) for
the last measured run and [auction coverage](AUCTION_COVERAGE.md) for
the instruction inventory.

```sh
(cd formal && lake build SoraSwap.AuctionPrivate)
make verify-lean-bytecode
```
