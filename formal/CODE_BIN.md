# DLMM bin quotes and swap replay

The bytecode gate checks `quote_bin` at PC 688 in the DLMM router.
[CodeBinImage.refines](SoraSwap/CodeBinImage.lean) proves equality
with [RouteBinQuote.quoteBin](SoraSwap/RouteBinQuote.lean) on every
decoded argument tuple. The result distinguishes rejection, a zero
quote and a positive quote. Quantities below count units of 10⁻²⁸.

## From the router image to a single offer

The generated proof `binPrograms` requires a router in the compiled
bundle and checks every image with that owner. It builds on
`routeBundle` for the asset fields, scale helper and shared literals.
`binCorrect` proves the entrypoint, callable signature, public read
role, absence of reachable principal or nested calls under the control
flow model, and value agreement.

* [CodeBinMachine](SoraSwap/CodeBinMachine.lean) extracts the guards,
  scale lookups, fee check and rounding operations for signed directions
  0, 1 and all other values. It checks the frame at the inlined price
  block and discards scratch values before resuming.
* [CodeBinPriceMachine](SoraSwap/CodeBinPriceMachine.lean) extracts the
  price initialization, loop and exit on the same image.
  [CodeBinPrice](SoraSwap/CodeBinPrice.lean) checks the signed ID range
  from −200000 to 200000, steps from 1 to 100000, the 18-iteration
  budget, the bound on intermediate products, downward rounding and
  the reciprocal for negative IDs. Success returns the modeled price
  in register 24 at PC 1017.
* [CodeBinPayload](SoraSwap/CodeBinPayload.lean) checks all ten input
  names, types and positions, the numeric representation bounds and
  canonical round trips. The continuity gate compares its signature
  with the Kotodama view. The compact JSON theorem covers ordered
  string leaves. The surrounding RPC envelope is outside its scope.
* [CodeBinOffer](SoraSwap/CodeBinOffer.lean) recovers gross input from
  the returned output. When an offer reaches the positive payable
  limit, equality included, it uses the least aligned gross input
  that funds that output. A dust offer can have a positive gross
  and pay zero. Such a visit incurs no fee or reserve write.

## Comparing the two calculations

[CodeBinForward](SoraSwap/CodeBinForward.lean) models the pool's
`swap_plan` as a single forward loop with a cursor, remaining input,
output, visit count and an ordered list of fills. Its `executed` theorem
shows that acceptance and the exact pair of amounts agree with
[SwapExecution](SoraSwap/SwapExecution.lean) for valid links.
[CodeBinCursor](SoraSwap/CodeBinCursor.lean) includes a live active bin
and skips a retired anchor. [CodeBinAccumulator](SoraSwap/CodeBinAccumulator.lean)
bounds every push by the number of visits and the 64-entry capacity.

[CodeBinReplay](SoraSwap/CodeBinReplay.lean) recomputes the same
execution using the extracted router view at every visited bin.
The snapshot must have matching asset scales, directed links and
cached prices for the physical IDs. The two computations share
the impact rule and accounting definitions. The replay checks
input alignment, output minimum and the full-spend flag. It recovers
the same visits, ordered reserve changes, fees and unspent input.
[CodeBinRouter](SoraSwap/CodeBinRouter.lean) uses it as the child
answer for the direct quote and both swap directions. The actual
router makes one request to the pool. The loop is a source model.
The [pool proof](CODE_POOL.md) uses extracted pool arithmetic and the
terminal debit checks inside this model, then connects the public
entrypoints and ordered transfers to the signed settlement.

[CodeBinExample](SoraSwap/CodeBinExample.lean) starts with 300 units
of base input and a 1% fee. The directed keys 0 and 1 correspond to
physical bins 0 and −1.

| Physical bin | Spent | Fee | Net deposit | Payout | New base | New quote |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 100 | 1 | 99 | 99 | 199 | 10 |
| −1 | 200 | 2 | 198 | 179 | 278 | 221 |

The rounded reciprocal of 1.1 makes the second payout 179. The
full-fill request passes at a minimum of 278 and fails at 279.
With the example's tighter liquidity cap, only 230 units are used
for 215 output. With its tighter impact bound, only the first bin
trades. Both partial outcomes fail a full-fill request.

## Receipts and privacy

[CodeBinHistory](SoraSwap/CodeBinHistory.lean) takes the opening bin
step and the pre-payment snapshot from an accepted history.
[CodeBinSettlement.changed](SoraSwap/CodeBinSettlement.lean) associates
a changed mirror answer with a signed payment in an audited history.
The resulting trace accounts for the trader's exact debit and credit,
the unchanged router balances and the protected signing key.
[CodeBinTranscript](SoraSwap/CodeBinTranscript.lean) reconstructs each
request and reply in order. The source, trace and rows are unique for
the fixed history, image, quote host and record ID.

For fixed public inputs, [CodeBinPrivacy](SoraSwap/CodeBinPrivacy.lean)
allows arbitrary changes to host data and checked images while the
two effective ticks, including lookup failures, agree. A readable
asset with no explicit scale and one with scale 28 have the same tick.
The quote, its rejection and the replay transcript are invariant.

[CodeBinPublication](SoraSwap/CodeBinPublication.lean) appends the
compact queries and decimal replies for the selected payment to
the [router disclosure](CODE_ROUTER.md#public-data-and-signing-keys).
It requires successful decoding and one credential scan across the
whole concatenation. This covers matches spanning chunks and the
escape-decoded stream, including the charged and signing profiles,
other active signers, selected idle profiles and supplied private
strings. The key-file and DER result also requires stable credential
readings and the specified writer. Queries, amounts, trader and
history fields are public in this model.

Run `make verify-lean-bytecode` for the image gate and `make verify-lean`
for the library and regression workflow. These results assume
representable arithmetic, faithful modeled host operations, stable
snapshots, trusted admission and the stated history checks. They do
not authenticate a chain snapshot, prove a cryptographic primitive,
or cover timing, process memory, transport and other logs.
