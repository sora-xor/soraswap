# Which argument records can be reconstructed

The [reserve payment](NativeOperationExample.lean) uses the argument
`"amount":"1"`. Lean constructs the 181 bytes expected for the
corresponding `EntrypointArgumentRecordV1`. Reading those bytes with the
public signature returns `"1"` and the same [quantity pointer](NUMERIC_FRAMES.md)
at position zero. That pointer decodes to exactly the amount moved.

This is a reconstruction from approved inputs. The receipt theorem
does not extract a record from the signed transaction. It supplies
the bytes used in the [additional browser transaction comparison](CALL_PAYLOAD.md).

## Coverage

The [parameter inventory](SoraSwap/NumericCoverage.lean) comes from the
87 public writers in the [checked ABI](ASSET_ARGUMENTS.md).

| Writers | What Lean constructs |
| ---: | --- |
| 3 without parameters | The proof establishes absence of both the argument payload and the argument record. |
| 31 with only numeric parameters | The complete schema frame, marked schema hash and record, including every pointer in declaration order |
| 53 with identifier parameters | The complete record under the selected chain and [identifier profile](IDENTIFIERS.md), with rejection on failed identifier validation |

The 84 nonempty writers use 57 distinct ordered parameter lists.
`cover.policy_manager.fund_reserve` and `farms.farm.fund_rewards`
both take a single quantity called `amount`. The schema alone cannot
choose the contract or method. Those checks remain part of the
[signed operation](OPERATIONS.md). The [call comparison](CALL_FRAMES.md)
also checks the supplied executable against the approved target and code.

## What is bound

* [CompactField](SoraSwap/CompactField.lean) recovers a field and
  the untouched suffix. It covers the one-byte and two-byte compact
  length encodings used here, with field lengths below 16,384 bytes.
  It proves lossless decoding of bounded vectors with an eight-byte
  little-endian count. The proofs establish the required bounds for
  every use in this fragment.
* [EntrySchema](SoraSwap/EntrySchema.lean) encodes each name and
  nominal type in declaration order. Every current writer has at most
  13 parameters and each name uses at most 25 UTF-8 bytes. This gives
  a conservative bound of 687 bytes on the complete schema frame.
  The hash input includes the domain string, its terminating zero and
  the whole schema frame. The marked [BLAKE2b-256](DIGESTS.md) value
  here is separate from the [BLAKE3 argument digest](ARGUMENT_DIGESTS.md).
* [SchemaOrder](SoraSwap/SchemaOrder.lean) proves that the schema bytes
  determine the entire parameter list within the stated count and
  name bounds. If two different lists give the same marked hash,
  their raw digests agree or differ only at the overwritten bit.
* [EntryRecord](SoraSwap/EntryRecord.lean) places the marked schema
  hash before the ordered atom vector. Both outer frames use the
  compact layout flag and their own type identifiers. A numeric-only
  writer has at most eight parameters. With at most 148 bytes per
  pointer, the proof bounds its record by 1,395 bytes. The inverse
  recovers the schema hash and all pointer bytes, including repetitions.
* [RecordData](SoraSwap/RecordData.lean) assembles only pointer atoms.
  [RecordProof.known](SoraSwap/RecordProof.lean) shows that the model
  accepts a candidate as the same checked values at fixed parameters
  exactly when every byte matches. In particular, appending data,
  truncating the record
  or substituting another pointer cannot preserve acceptance as those
  values. This result requires no hash injectivity assumption.

[RecordBinding](SoraSwap/RecordBinding.lean) carries the reconstruction
to the same approval, delivery and ABI position as the principal
instruction. In a nonempty numeric-only record, `amount` applies
when the selected instruction's quantity operand has a syntactic
link to a parameter. It connects the pointer at that position to
the mantissa, scale and exact ledger movement. The [wallet proof](NativeWalletAuthority.lean) retains the
certificate as a proof witness at the protected debit.

## What a reader learns

With a public parameter list and a reconstructed numeric record,
[RecordDisclosure](SoraSwap/RecordDisclosure.lean) can recover every
field lookup, every typed numeric value and the canonical argument
digest. The readers need no signer or account directory. At fixed
parameters, two records from the checked calls agree exactly when the
original field lists are permutations. This result allows changes
to other parts of the delivery only while the premises remain true.

[MixedDisclosure](IDENTIFIERS.md#disclosure-and-identity) extends these
results to every admitted identifier and numeric position. The reader
needs the chain and validation profile as well as the parameter list.
Use `MixedBinding.inspect` for the comparison with a specific approved
ticket, including absence. Treat the record as sensitive.
The [wallet statement](WALLET_STATEMENT.md) omits the record bytes
but can still reveal individual amounts. The argument proof makes no claim about
the secrecy of the HTTP body, transaction bytes, diagnostics or other
observations outside the modeled release function.

## Evidence and limits

Run `make verify-lean` from the repository root to include the joint
payment proof. For the record checks separately, run these commands.

```sh
(cd formal && lake build && lake env lean -DwarningAsError=true Audit.lean)
python3 scripts/check_argument_record.py ../iroha --vectors formal/SoraSwap
python3 -m unittest discover -s tests -p 'test_argument_record.py'
python3 -m unittest discover -s tests -p 'test_asset_continuity.py'
```

[Four kernel examples](SoraSwap/RecordVectors.lean) compare exact
schema bytes, hashes and record bytes. The shared example uses
Iroha's `fixtures/kotodama/entrypoint_argument_record_v1.json` with
four numeric arguments, a boolean and two blob pointers. The three
SoraSwap examples cover reserve funding, an eight-parameter policy and
a maximum mantissa. The [independent checker](../scripts/check_argument_record.py)
reconstructs these vectors, checks selected Rust source regions and
checks the schema inventory and a maximum-mantissa sample for each
numeric-only signature.

The model assumes the reviewed compact layout, type identities,
alignment, successful native admission and faithful handoff. It
does not prove equivalence to the Rust derives, compiler or VM.
The [identifier](IDENTIFIERS.md) and [call](CALL_FRAMES.md) proofs give
separate evidence for their projections. The [browser payload proof](CALL_PAYLOAD.md)
checks placement and metadata under extra hypotheses. Actual deployment
and faithful execution remain open.
