# Reading the arguments of an asset call

For the current 87 public writers, Lean can compare a proposed record
with an approved ticket at the selected chain. The 31 numeric signatures
use the [numeric record construction](ARGUMENT_RECORDS.md). The other
53 nonempty signatures include 70 identifiers alongside any numeric
values. Three writers have no parameters and require an absent record.

The comparison is conditional on the approval evidence. It is a local
Lean function. The receipt supplies its inputs and a proof of what
success would mean. A receipt alone does not supply the proposed bytes
or prove that the signer submitted them. The [transaction check](CALL_PAYLOAD.md)
takes that extra step for the supported browser path.

## What the comparison checks

[MixedBinding.inspect](SoraSwap/MixedBinding.lean) takes an identifier
profile, chain discriminant, ticket and optional record. Given the
certificate for that ticket, there are three possibilities.

| Approved arguments | Accepted candidate |
| --- | --- |
| No parameters | Only absence |
| At least one parameter and every identifier is admitted | One exact record with all fields in ABI order |
| An identifier fails validation | No candidate, including absence |

[MixedRecord](SoraSwap/MixedRecord.lean) distinguishes a construction
failure (`none`) from successful absence (`some none`). A supplied
record must match the complete re-encoding, including the schema hash,
field order and lengths. Its inverse recovers the exact typed values
at the fixed ABI. This argument uses neither hash injectivity nor a
trusted record decoder. The [numeric specialization](SoraSwap/RecordProof.lean)
keeps its tighter 1,395-byte bound. The common bound is 4,659 bytes
for up to 13 pointers of at most 336 bytes each. Both bounds concern
the reviewed writer signatures.

[MixedRows](SoraSwap/MixedRows.lean) and [MixedAtom](SoraSwap/MixedAtom.lean)
preserve every typed value and its list position. The 125 numeric
positions still use the [numeric codec](NUMERIC_FRAMES.md).
[MixedOperands](SoraSwap/MixedOperands.lean) connects a directly linked
principal operand to its signed field, declaration index and actual
pointer. For quantities this yields the exact scaled ledger amount.
For accounts and assets it yields the identifier bytes and the
corresponding selection by the supplied resolver. The resolver's
agreement with a live chain remains an assumption. A computed operand
without a direct parameter link requires its own contract proof.

## Accepted identifiers

[Identifier.read](SoraSwap/Identifier.lean) checks the expected type and
requires the input to match the canonical spelling exactly.

| Kind | Positions | Lean checks |
| --- | ---: | --- |
| Name | 55 | 1–255 UTF-8 bytes, character exclusions and the supplied NFC decision |
| Domain | 1 | Two ordered labels of 1–63 bytes, lowercase ASCII letters, digits, hyphens and underscores, no edge hyphens and the supplied domain decision |
| Asset | 7 | Exactly 28 Base58 digits, version byte 1, a 16-byte UUID with v4 and variant bits, and four checksum bytes from BLAKE3 |
| Account | 7 | The selected I105 discriminant, canonical spelling and the 50-byte account layout with the reviewed header and curve conditions |

[IdSyntax.Profile](SoraSwap/IdSyntax.lean) supplies the NFC and UTS #46
decisions. The first must recognize strings already in NFC. The second
must require successful native processing with the original ASCII label
as the result, including applicable IDNA and hyphen checks. The finite
[example profile](SoraSwap/IdentifierSamples.lean) is only for test cases.
The correspondence of these decisions to ICU and the native libraries
is external. The [asset proof](SoraSwap/AssetAddress.lean) establishes
fixed-width recovery and uniqueness of accepted text. Neither format
proves registration, account ownership or authority to transfer.

[IdentifierBody](SoraSwap/IdentifierBody.lean) encodes UTF-8 strings,
nested domain labels, individually framed UUID octets and counted
account bytes. [IdentifierFrame](SoraSwap/IdentifierFrame.lean) adds the
nominal schema, flags, length, checksum, pointer tag and marked frame
hash. The parser checks the complete envelope after decoding.
[Rejection proofs](SoraSwap/MixedControls.lean) cover wrong-chain
accounts, changed bytes, truncation and appended data.

## Disclosure and identity

With the profile, chain and public parameter list, a holder of the
reconstructed record can recover **all argument values**, including
account and asset literals, and the canonical argument digest.
[MixedDisclosure.exact](SoraSwap/MixedDisclosure.lean) proves that at
those fixed inputs, two accepted records are identical exactly when
the original field lists differ at most by a permutation. Original
JSON field order need not be recoverable.

The account pointer carries no discriminant. The same bytes render
differently on different chains. The selected discriminant must come
from the authorized context. Likewise, the record alone cannot
distinguish two contracts with the same parameter list. The
[executable comparison](CALL_FRAMES.md) checks the target separately.

## Reproduce

Run `make verify-lean` for the joint receipt and wallet proofs. The
focused checks are available independently.

```sh
(cd formal && lake build && lake env lean -DwarningAsError=true Audit.lean)
python3 scripts/check_identifier_frames.py ../iroha --vectors formal/SoraSwap
python3 -m unittest discover -s tests -p 'test_identifier_frames.py'
```

The [source checker](../scripts/check_identifier_frames.py) compares
reviewed native source, dependencies, a public account fixture and a
saved digest for the 53 identifier-bearing examples. The digest came
from a separate Rust comparison using corresponding serializers and
types. The command recomputes the Python examples and checks the Lean
fixtures. Lean checks [six individual frames](SoraSwap/IdentifierVectors.lean)
and [four complete records](SoraSwap/MixedVectors.lean) in the kernel.
These provide agreement on fixed inputs. Equivalence to the native
compiler, derives, VM execution and runtime admission remains open.
