# Checking a projected contract call

The argument record for a one-unit reserve payment could also describe
a one-unit farm funding request. The address, code and method identify
the intended operation. [CallBinding.inspect](SoraSwap/CallBinding.lean)
compares a proposed bare Norito `Executable::ContractCall` with those
fields, the supplied local artifact and the approved arguments.

**The caller supplies the executable bytes.** The check is part of the
Lean model. It does not extract these bytes from the transaction, change
the browser or install a new production signing check.

## Exact comparison

[CallArtifact](SoraSwap/CallArtifact.lean) hashes the IVM domain
`iroha:ivm:contract-artifact:v1`, a single zero byte and the entire
supplied artifact, including its execution header. It uses unkeyed
BLAKE2b-256 and sets the last byte's low bit. Lowercase hexadecimal
must agree with the preparation and the local verifier comparison.
The image bound is 16 MiB. The proof characterizes equality after the
marker, including the possibility of two digests differing in that bit.
It does not deduce artifact equality or program behavior from a hash.

[CallFrame](SoraSwap/CallFrame.lean) constructs four fields in order.

1. The exact UTF-8 address spelling
2. The 32 code hash bytes
3. The exact UTF-8 entrypoint
4. The absence tag, or a presence tag and the counted [argument record](IDENTIFIERS.md)

The enclosing executable starts with the four-byte little-endian
variant index 1. The compact length and invocation follow. This is
the bare enum within the transaction. Enclosing transaction lengths
and other transaction fields are separate. The structural parser
requires complete re-encoding and the supported size bounds. It
preserves literal addresses, including their spelling. Native address
admission, code admission and ABI checks need their own evidence.

[NativeOperation.Signed](NativeOperation.lean) supplies a
`CallBinding.Certified` witness for the same delivery, chain, ticket and
typed values as the retained ledger step. The [wallet debit](NativeWalletAuthority.lean)
keeps this evidence in the proof. In this setting the following results
apply.

* `CallBinding.exact` characterizes acceptance of a candidate. Every
  byte of the invocation and enclosing tag must match. The argument
  branch requires either a parameterless ticket or the full record
  proof for that ticket.
* `CallBinding.complete` proves existence for a 60-byte address exactly
  when the image fits the bound, its marked hash matches and the arguments
  are admitted. The maximum method size used by the proof follows from
  the checked public root inventory.
* [CallControls](SoraSwap/CallControls.lean) proves rejection for
  substituting a target, mismatching the image hash, omitting a required
  record, invalid identifiers or changing accepted bytes. The result is
  independent of other delivery and ticket fields when address, method,
  parameter list, arguments and expected code hash stay fixed.

## Contract addresses

[ContractLiteral](SoraSwap/ContractLiteral.lean) proves round trip and
uniqueness of the canonical V1 spelling. A 29-byte payload occupies 47
five-bit groups, with three zero padding bits. Adding `irohac1` and six
checksum characters gives exactly 60 UTF-8 bytes. The canonical checker
re-encodes the payload with Bech32m. The native reader accepts both
checksum variants and discards leftover bits. The width proof uses only
the structural conditions common to these spellings.

[ContractOrigin](SoraSwap/ContractOrigin.lean) frames the domain tag,
32-byte network, big-endian dataspace and deployment nonce, and the
length-prefixed canonical deployer bytes. Lean recovers each field from
that preimage. Equal derived addresses imply equal dataspaces and either
identical inputs or distinct preimages with the same first 20 bytes of
BLAKE3 output. The address exposes the dataspace. It cannot authenticate
a deployed image or recover the original deployer by itself.

[ContractTarget](SoraSwap/ContractTarget.lean) links an explicitly
confirmed deployment to the network, preparation and submitted address.
It does not assume the caller deployed the contract. The
[shared example](SoraSwap/ContractVector.lean) and
[Rust probe](../scripts/native_intent_frames.rs) use a public test key,
fixed network, nonce and dataspace. The example checks the digest prefix,
rendered address, parsing and rejection of a changed checksum.

## What the bytes reveal

[CallDisclosure](SoraSwap/CallDisclosure.lean) recovers the literal
address, expected code hash, entrypoint and optional record. With the
public ABI, chain and identifier profile it also recovers the canonical
argument bytes, including the empty case. For two checked calls under
the same ABI, profile and chain, the executable bytes are identical
exactly when the addresses, marked code hashes and entrypoints agree
and the argument lists are permutations.

The bare executable omits the signer, network, timestamp, fee and
remaining transaction fields. A matching executable does not authenticate
a user or establish equality of two transactions. Treat the call bytes
as sensitive. The wallet statement adds no call bytes. The comparison
does not provide secrecy for user data deliberately included in a field.

## Evidence and remaining work

```sh
make verify-lean
python3 scripts/check_call_frames.py ../iroha --vectors formal/SoraSwap
python3 -m unittest discover -s tests -p 'test_call_frames.py'
```

The [source checker](../scripts/check_call_frames.py) reviews the
[local verifier](../tools/contract_deploy/src/call_intent.rs) and the
upstream builder, hashing and encoding paths. It checks synthetic
fixtures for all 87 signatures against an inventory digest from a
separate Rust comparison using equivalent carriers and native codecs.
The gate checks the saved digest without rebuilding the probe. The
[kernel examples](SoraSwap/CallVectors.lean) recompute the synthetic
artifact hashes as well as the bytes.

| Example | Invocation bytes | Executable bytes |
| --- | ---: | ---: |
| DLMM hook tick with absent arguments | 116 | 121 |
| Cover reserve funding | 303 | 309 |
| n3x fee claim | 356 | 362 |
| Launchpad sale creation | 1,617 | 1,623 |

The [browser payload comparison](CALL_PAYLOAD.md) connects this
projection to the remaining transaction fields, local and submitted
bytes and [signature proofs](DIGESTS.md) when the extra check passes.
These checks leave correspondence with deployed artifacts, the Rust
compiler, VM and native admission outside Lean.
