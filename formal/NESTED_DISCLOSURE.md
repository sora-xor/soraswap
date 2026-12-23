# Credential names in signed browser payloads

The [console](../scripts/serve_contract_console.py) and
[trader](../scripts/serve_trader_ui.py) POST handlers check the entire
parsed request before selecting a signer. On the estimated `/api/call`
path they pass the original `payload` into the detached call when it is
present and non-null.

[NestedDisclosure.lean](SoraSwap/NestedDisclosure.lean) follows that
payload through the [signed body codec](BODY_CODEC.md). The guarantee is
about names on the [extracted credential list](SoraSwap/PrivacySource.lean).
An argument named `private_key` may hold only null or the empty string.
A secret in an ordinary string such as `note` can still be sent. This
policy provides no encryption or general detection of secrets.

## What Lean proves

* `blocked` excludes a send if any classified member of the input tree
  has another value. This includes empty arrays, empty objects, false,
  zero, whitespace and nested fields in arguments the handler omits.
  The public evidence exception for native authorization does not apply.
* `Encoded` relates a parsed [privacy tree](SoraSwap/Privacy.lean) to
  compact nested JSON. It permits any reordering of each object's
  members, including recursive sorting. Array order is preserved.
  `read_pair` recovers arbitrary quoted keys, even those containing
  colons, control characters and escaped quotes. `fragment` supplies
  the framing obligation from the outer codec.
* `inspect_eq` proves that the executable reader preserves both the
  credential verdict and whether a value is null or empty text. This
  also covers rejected values. Sorting cannot change which requests
  pass. `copied_verdict` covers absent and null payload omission.
* [IntentCredentials.recovered](SoraSwap/IntentCredentials.lean) extends
  this check to the [local verifier's input](CALL_PAYLOAD.md). It covers
  frames passed to the verifier even when no HTTP submission follows.
  The proof assumes the prefix decoder recovers ordered typed rows with
  nested values normalized to the sorted compact HTTP representation.
  The helper can also see the original key orders. `delivered` shows that
  the helper and HTTP body recover the same decoded payload.
* `protected_wire` binds the result to the exact
  [browser delivery](SoraSwap/BrowserSubmission.lean), including its
  signing evidence. The decoded payload agrees with the prepared
  argument. Every classified member at every depth is null or empty
  text. `Protected.alias` includes the [case and punctuation
  variants](SoraSwap/FieldNames.lean).
* `Protected.packet` recovers this guarantee from the body and
  authentication headers available to the [observer](SoraSwap/BrowserTransport.lean).
  Applying either browser display filter to that payload removes even
  the classified names holding null or empty text. The send guarantee
  is independent of display filtering.

## Assumptions and limits

The input is a successfully parsed browser object with unique keys.
Classification uses the host's Unicode lowercase result followed by
the ASCII filter. Cross-runtime comparisons require compatible lowercase
mappings. `Copied` requires that the browser handoff and nested serializer
preserve the selected value according to `Encoded`, including sufficient
reader depth. This assumes no intervening mutation. The model takes
scalar spellings from the host. It proves parsing properties on that
representation only. The reader is unsuitable for validating untrusted
bytes or enforcing a depth limit.

The prepared fee still needs its own framing and semantic checks.
The nested result excludes upstream data, headers, free text, embedded
JSON strings, shell submissions and other routes. It retains the
[signer model's assumptions](PRIVACY.md) about native intent, cryptography
and host execution. It cannot establish a peer's interpretation or user
consent.

## Offline checks

Run from the repository root with Python, Node and the pinned Lean toolchain.

```sh
python3 scripts/check_privacy.py
python3 scripts/check_body_codec.py
python3 scripts/check_nested_disclosure.py
(cd formal && lake build SoraSwap.NestedDisclosure)
python3 -m unittest discover -s tests -p 'test_nested_disclosure.py'
```

The [source check](../scripts/check_nested_disclosure.py) verifies the
early returns, selector reads and payload forwarding in both handlers.
It reuses the request, display and estimated-call checks.
[Tests](../tests/test_nested_disclosure.py) exercise both POST methods
with mocked environment lookup and submission. They compare synthetic
compact bodies against the Lean reader and both JavaScript display
helpers. A separate Lean witness uses the complete synthetic signing
run. These checks sample runtime behavior and detect reviewed source
changes. They leave Python, JavaScript and their JSON implementations
outside the kernel proof.
