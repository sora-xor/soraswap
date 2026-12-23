# Signed call body bytes

[BodyCodec.lean](SoraSwap/BodyCodec.lean) proves recovery of the outer
UTF-8 request object used for detached calls. In the estimated browser
branch, `delivery` supplies the `BrowserSubmission.Delivery.decoded` proof
from executable encoding and decoding functions. The generic signing
models still accept other codecs with their own proof obligations.

## What Lean proves

* `unquote_quote` recovers every Lean string, including quotes, backslashes,
  ASCII controls and non-ASCII characters. `Fragment.boundary` proves by
  induction that a nested string, array, object or delimiter-free primitive
  preserves the scanner state at every starting depth. `framed_nat` covers
  decimal timestamps and TTLs.
* `round_trip` and `injective` cover any subset of the reviewed call keys.
  Every present value and every missing key survives encoding and recovery.
  Raw fields must pass the framing check. A raw top-level comma or an
  unfinished string fails that check.
* `valid_wire` derives the submitted schema from the browser send and
  detached dictionary overwrites. The caller supplies framing for the
  optional payload and quoted fee. `Fragments.of_nested` derives it from
  their recursive structure. `authenticated` then gives the original
  [browser binding](SoraSwap/BrowserSubmission.lean) for the decoded bytes,
  including the authority, contract, entrypoint, payload, quote and signing
  tool results.
* `preparation_distinct` separates a preparation from a submitted body on
  the same route. Nested keys named `signature_b64` cannot create that
  top-level field. `credentials_absent` excludes every top-level name
  classified by the extracted request credential list after ASCII
  normalization. Payload contents and values in otherwise allowed fields
  remain visible to the recipient. [Nested disclosure](NESTED_DISCLOSURE.md)
  adds a recursive guarantee for the payload copied by either browser
  handler. Classified members can carry only null or empty text.
* `substitution` proves that two valid canonical requests with equal
  signing messages and different valid field maps have distinct body
  bytes with the same digest. The proof explicitly allows hash collisions.

## Link to asset operations

[SignedExample](SoraSwap/SignedExample.lean) proves that the original fields
and final fee meet the codec requirements. The `valid_submission` lemma
preserves them through the four detached submission overwrites.
[BrowserExample](SoraSwap/BrowserExample.lean) builds its delivery from
the actual modeled send, the framing of both nested values and the same
outer codec. The reserve-funding and [effect permit](EFFECT_AUDIT.md)
examples now recover fields directly from these signed bytes. The examples
use a published test key. [BodyBytes](SoraSwap/BodyBytes.lean) proves
that the UTF-8 stream used for the [SHA-256 computation](DIGESTS.md)
agrees with this encoding. The fee reader covers two fixture fees.
The one-unit contract interpretation, permit and host admission remain inputs.

## Scope and reproduction

The [source check](../scripts/check_body_codec.py) extracts the union of
shell call keys and detached dictionary keys and compares their sorted
order with Lean. It reuses the canonical request check for compact
separators, Unicode, UTF-8 and the signer and transport handoffs. The
[tests](../tests/test_body_codec.py) exercise a complete synthetic Lean
delivery and compare the model against bytes observed at both Python
handoffs with the signer and HTTP opener mocked. They also change the
schema and serialization settings to check that drift fails.

Run from the repository root with the pinned Lean toolchain.

```sh
python3 scripts/check_body_codec.py
python3 -m unittest discover -s tests -p 'test_body_codec.py'
```

The model treats payloads and fees as their already serialized compact
JSON. It assumes faithful Python serialization of these fragments, the
existing fee semantics and successful UTF-8 encoding. Framing only
checks member boundaries. It does not validate numeric syntax, semantic
types, duplicate nested keys or arbitrary input from a peer. Source
checks and differential tests do not prove equivalence of the Python
runtime, cryptographic algorithms or the receiving parser. See
[the privacy proof scope](PRIVACY.md) for the remaining trust boundaries.

The [typed asset approvals](ASSET_ARGUMENTS.md) additionally require an exact inverse for one payload family. Every argument is a quoted string, including the quantity in `{"amount":"1"}`. The three parameterless asset writers omit the payload. The verifier checks the declared keys and canonical number spellings after recovering the outer request. Other browser calls still use the framing result above.

## Information visible to the recipient

[BrowserTransport.lean](SoraSwap/BrowserTransport.lean) defines an executable
reader of the submitted body and modeled account authentication headers.
For successful estimated sends, `sent` recovers the authority, contract
address, entrypoint, optional payload, creation time, TTL, quoted fee,
transaction bytes, verification key, HTTP timestamp, nonce and both
signatures. Rebuilding the packet from those values gives the original
body bytes and headers.

The `history_iff` theorem gives both directions for ordered lists of successful
deliveries. Packet equality implies equality of all these disclosures, and
equal disclosures produce equal packets. The signing secrets, simulation
results and process transcripts may differ. The theorem uses the concrete
codec on both sides. It makes no claim about failed attempts, endpoint
selection, extra headers, the contents of signatures or other channels.
The reader only has a correctness specification on the encoder's image.
