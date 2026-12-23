# How a signed amount becomes a numeric argument

In [reserve funding](NativeOperationExample.lean), the signed string
`"1"` decodes to one whole unit of principal. The ledger represents this
as 10²⁸ atomic units. The numeric argument uses the six body bytes
`01 00 00 00 01 00`. The first four give a mantissa length of one,
the fifth encodes the positive value one and the last gives scale zero.
The example checks the complete 85-byte pointer envelope and locates it
at position zero in the model of the call.

For a valid [signed operation](OPERATIONS.md), Lean now proves that
the verified fields determine an ordered list of typed values with a
canonical numeric encoding. It proves agreement between the incoming
text and the reconstructed bytes. The proof does not inspect bytes
executed by a live VM.

## Coverage of public writers

[NumericCoverage.inventory](SoraSwap/NumericCoverage.lean) evaluates the
[ABI table](SoraSwap/AssetSignatures.lean) checked against the contract
sources. The 87 writers have 196 parameters. Three writers take no
parameters and 31 take only numeric parameters. In the other 53
signatures the proof keeps identifier positions as typed literals.

| Parameter | Count | Representation checked in Lean |
| --- | ---: | --- |
| Quantity | 67 | Numeric pointer with a nonnegative mantissa and a scale |
| Integer | 55 | Numeric pointer with a signed mantissa |
| Decimal | 3 | Numeric pointer with a signed mantissa and a scale |
| Name | 55 | Typed string |
| Account | 7 | Typed string |
| Asset definition | 7 | Typed string |
| Domain | 1 | Typed string |

[NumericCoverage.pointers](SoraSwap/NumericCoverage.lean) proves that
every position in a successfully decoded numeric-only signature has a
checked numeric packet. The proof applies to the numeric positions in
mixed signatures through [NumericRecord.checked](SoraSwap/NumericRecord.lean).
Empty parameter lists produce no atoms.

## From text to a pointer

1. [NumericScalar](SoraSwap/NumericScalar.lean) takes the canonical
   [numeric strings](ASSET_ARGUMENTS.md#exact-numeric-strings) accepted
   by the asset verifier. A quantity or decimal with mantissa `m` and
   scale `d` has ledger value `m × 10^(28 − d)`. The integer is
   unscaled. Valid scalars of a given kind with the same typed value
   have identical mantissa and scale.
2. [Mantissa](SoraSwap/Mantissa.lean) proves the exact range for up
   to 64 bytes of signed little-endian two's complement. Zero uses no
   bytes. Decoding is a left inverse, the encoder minimizes the length,
   and the shortest representation is unique. A four-byte little-endian
   count precedes those bytes. Decimals and quantities append a single
   scale byte, at most 28.
3. [NumericFrame](SoraSwap/NumericFrame.lean) prepends a 40-byte header
   containing the magic, version, nominal schema, compression field,
   body length, CRC and layout flags. [NoritoChecksum](SoraSwap/NoritoChecksum.lean)
   checks CRC-64/XZ with a reflected register trace and proves that
   processing consecutive segments gives the same result as processing
   the concatenation.
4. [PointerEnvelope](SoraSwap/PointerEnvelope.lean) prepends the
   two-byte big-endian type, version one and four-byte big-endian
   frame size. It appends the [marked BLAKE2b-256 hash](DIGESTS.md)
   of the frame. The total length is at most 147 bytes for integers
   and 148 for decimals and quantities.

`NumericFrame.exact` proves both directions of the offline parser.
It accepts precisely the canonical encoding of a valid scalar. Parsing
checks the type and full encoding, including the length fields, checksum
and marked hash. The decoder can recover the entire frame, so uniqueness
does not depend on cryptographic collision resistance.

## From a pointer back to a signed field

[NumericRecord.restore](SoraSwap/NumericRecord.lean) pairs the ordered
atoms with the ordered parameters, requiring the corresponding kind
and the same number of positions. Lean proves that the original typed
values are recovered. Two checked lists with the same parameter list
have equal projections exactly when their typed values agree.

[NumericRecovery.canonical](SoraSwap/NumericRecovery.lean) goes further.
For a valid ticket and complete ABI, restoring the keys from the
signature and rendering the fields recovers exactly the [canonical
bytes used for BLAKE3](ARGUMENT_DIGESTS.md). This works even when the
signed fields were submitted in a different order. The argument list
alone cannot identify the chosen contract and method.

[ArgumentOperands.Bound.quantity](SoraSwap/ArgumentOperands.lean) ties
each directly forwarded principal field to the numeric pointer at the
correct ABI position. Its mantissa and scale recover the exact movement
in ledger units. This requires a syntactic link from the operand to
the parameter. A price calculation, quote, local variable or storage
read may require a separate functional proof.

## Reproduce

Run `make verify-lean` to include the generated payment theorem. For
the numeric checks separately, run these commands from the repository
root with the sibling Iroha checkout.

```sh
(cd formal && lake build && lake env lean -DwarningAsError=true Audit.lean)
python3 scripts/check_numeric_frame.py ../iroha --vectors formal/SoraSwap
python3 -m unittest discover -s tests -p 'test_numeric_frame.py'
python3 -m unittest discover -s tests -p 'test_asset_continuity.py'
```

The [source checker](../scripts/check_numeric_frame.py) pins selected
Iroha routines and independently reconstructs all 18 public examples in
`fixtures/numeric_v1_golden.json`. The [Lean examples](SoraSwap/NumericVectors.lean)
check the canonical string, body, frame and complete envelope. Further
[controls](SoraSwap/NumericControls.lean) check signed limits, invalid
scales, a redundant sign byte, mismatched nominal types and an
eight-parameter policy in ABI order.

## Scope

The record projection supplies a specification for the numeric atoms.
The [outer record proof](ARGUMENT_RECORDS.md) constructs the schema
hash for each nonempty writer and the complete record for the 31
numeric-only writers. The [identifier proofs](IDENTIFIERS.md) extend
the construction to the other 53 nonempty signatures. The [call
comparison](CALL_FRAMES.md) checks the bare executable separately.
The [browser transaction model](CALL_PAYLOAD.md) checks placement
within a bounded payload. Source comparisons and finite examples
leave the Rust compiler,
accelerated CRC implementations and host execution outside Lean.
The projection and raw frames can reveal amounts and identifiers. The [privacy results](PRIVACY.md)
apply to specified release functions under their stated assumptions.
