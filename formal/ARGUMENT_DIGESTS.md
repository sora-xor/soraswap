# Which arguments a payment used

The [one-unit reserve example](NativeOperationExample.lean) has the call
payload `{"amount":"1"}`. The local verifier should compute
`f4c579858f567c505b44e7c3faae08b00eef6af8a7cef5940b4152c6deb032a5`.
Lean proves that the [offline check](SoraSwap/ArgumentControls.lean)
accepts the recorded preparation. Keeping that digest while changing the
amount to `"2"` fails. Replacing all three recorded digests with the same
64 zeros also fails.

The generated [nativeRequest](NativeRequest.lean) theorem now checks
three different inputs for each recorded call submission.

| Input | Check | What it connects |
| --- | --- | --- |
| Canonical argument text | Unkeyed BLAKE3, 32 bytes in lowercase hex | Original fields, local comparison and recorded argument digest. Browser sends also require the stable preparation digest and code hash. |
| Local transaction bytes | [BLAKE2b-256](DIGESTS.md) with the transaction marker | Submitted payload, local bytes and inner Ed25519 message |
| Submitted HTTP body | [SHA-256](DIGESTS.md) in the canonical request | Request fields and outer Ed25519 message |

The [record proof](ARGUMENT_RECORDS.md) separately reconstructs the
schema hash and every argument record byte for admitted values. The
[call check](CALL_FRAMES.md) compares a bare executable and computes
the local artifact's domain-separated, marked BLAKE2b-256 hash.
The BLAKE3 value is a verifier comparison. Neither signature signs it
directly. In the fixture the transaction bytes are synthetic, and the
code hash is a test value. A [separate comparison](CALL_PAYLOAD.md)
reconstructs a bounded browser transaction. It requires additional
evidence and makes no claim about a deployed artifact.

## From the submitted fields to bytes

[ArgumentObject.read](SoraSwap/ArgumentObject.lean) accepts exactly the
compact [asset payload spelling](ASSET_ARGUMENTS.md) for distinct,
colon-free field names and string values. Order is free. Numeric JSON
leaves, repeated names, extra whitespace and alternative escape spellings
fail the check. The parser round trip requires the original spelling
before sorting, so two differently ordered submissions can still have
different HTTP bodies.

For this fragment the model orders names by their unescaped UTF-8 bytes,
re-encodes the object and takes its UTF-8 bytes. An absent payload maps
to the empty byte sequence. The model uses absence for zero-parameter
writers. The [native selection](../scripts/check_argument_source.py)
also allows an explicit `{}` in the schema-less zero-parameter case.
The offline check deliberately excludes that spelling. A schema-bearing
call retains its object. Agreement requires the right descriptor,
successful schema admission and the applicable native size limits.

Lean proves the following facts.

* `ArgumentObject.canonical` gives equality of encoded bytes exactly
  when the input lists are permutations of one another.
* [ArgumentCheck.correct](SoraSwap/ArgumentCheck.lean) proves both
  directions of the executable check. A successful input determines
  its original ordered fields and all recorded digest strings.
* [ArgumentOperands.establish](SoraSwap/ArgumentOperands.lean) uses
  the complete ABI and valid ticket. Reading the canonical representation
  preserves every lookup and the entire typed decoding. Each operand
  with a syntactic parameter link has a unique position and value in
  the typed arguments. The [numeric frame proof](NUMERIC_FRAMES.md)
  also recovers the canonical bytes from the ordered projection.
  A computed operand needs separate evidence.
* If a field lookup changes while two approved tickets retain the same
  digest, `ArgumentOperands.change` exhibits distinct byte strings with
  equal hash outputs. The proof does not assume or establish collision
  resistance.

## Hash computation

The model follows the [BLAKE3 reference implementation](https://github.com/BLAKE3-team/BLAKE3/blob/master/reference_impl/reference_impl.rs)
for unkeyed hashing with a 32-byte output. The proof separates the
executable algorithm from the conditions on an acceptable computation.

1. [Blake3Mix](SoraSwap/Blake3Mix.lean) checks the seven message schedules,
   word mixing and the change between columns and diagonals.
   [Blake3Block](SoraSwap/Blake3Block.lean) relates the compression
   output to a seven-round trace and proves little-endian packing and
   the final word XOR equations.
2. [Blake3Chunk](SoraSwap/Blake3Chunk.lean) checks a chain of 64-byte
   blocks, using the actual final length and the start, end and root
   flags. A full final block stays final.
3. [Blake3Shape](SoraSwap/Blake3Shape.lean) proves that the tree is
   uniquely determined, has consecutive chunk counters and reconstructs
   the input. Each internal node has a full power-of-two left subtree
   and a nonempty right subtree no larger than the left.
4. [ArgumentHash.exact](SoraSwap/ArgumentHash.lean) characterizes the
   output of the whole tree on inputs shorter than 2⁶⁴ bytes. Each
   parent takes the two child encodings in order, with counter zero.
   The empty message has a single root chunk. The lowercase hex encoding
   is injective on the resulting bytes.

## Signing, admission and settlement

[ArgumentVerifier.before](SoraSwap/ArgumentVerifier.lean) is conditional.
It assumes that a successful local verifier flag implies the modeled
comparison. Under that assumption, reaching the modeled signing step
requires the correct digest, artifact comparison, scope, fee and timing
checks. A digest mismatch prevents reaching that step. The separate
`payload_mismatch` theorem rules out signing if even one prepared
transaction byte differs from the local build. This holds for every
digest function. On an approved
browser delivery, `replay` reconstructs the comparison from the recorded
observations. The additional response checks in `admitted` are required
to conclude that admission echoed the digest, code and expected hashes.

[ArgumentDelivery.exact](SoraSwap/ArgumentDelivery.lean) covers every
browser send and direct call submission in the observed history.
Preparations alone and unrelated traffic add no comparison. Appending
events cannot repair a failed comparison.

[Signed operations](OPERATIONS.md) use the same ticket and delivery for
the verified fields, signer and event. For a protected positive debit,
[NativeWalletAuthority.Debited](NativeWalletAuthority.lean) carries the
argument evidence at that same earliest delivery. Spending limits still
come from the independent authorization policy. The [wallet
statement](WALLET_STATEMENT.md) adds no argument or credential columns.

The comparison reads the payload, digest strings and a browser code
equality result. `ArgumentDelivery.independent` holds that entire
projection fixed. The payload may itself contain account names or other
private text. Neither those bytes nor their digest should be treated as
anonymous. The [disclosure theorem](PRIVACY.md) concerns only the
modeled output. It assumes complete, authentic records and faithful
decoders. Runtime storage, erasure and transport remain outside it.

## Reproduce

Run `make verify-lean` from the repository root. For separate checks with
the sibling Iroha checkout, run the following commands.

```sh
python3 scripts/check_argument_source.py ../iroha
python3 scripts/check_argument_digest.py ../iroha --vectors formal/SoraSwap
python3 -m unittest discover -s tests -p 'test_argument_*.py'
python3 -m unittest discover -s tests -p 'test_asset_continuity.py'
```

The source check pins selected verifier, call descriptor and JSON paths.
The digest check uses the dependency lock and independently calculates
all [15 kernel vectors](SoraSwap/ArgumentVectors.lean), including
boundaries at 64, 1024 and 2048 bytes and four compact objects.

For an optional comparison with the locked source archive and locally
built libraries, supply paths to trusted files from the same build.
These commands do not fetch dependencies.

```sh
python3 scripts/check_argument_digest.py ../iroha --archive /path/to/blake3-1.8.7.crate \
  --blake3-rlib /path/to/deps/libblake3-HASH.rlib \
  --norito-rlib /path/to/deps/libnorito-HASH.rlib --rustc /path/to/rustc
python3 tests/check_blake3_mutations.py --iroha ../iroha --archive /path/to/blake3-1.8.7.crate
```

The archive comparison checks the checksum and portable compression
layout. The optional probe compiles and runs a Rust program with the
supplied libraries. Their provenance, the output of the compiler and
correspondence of the source projections with the running system remain
trust assumptions.
