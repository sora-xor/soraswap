# What Torii learns before transaction signing

An estimated browser call can disclose the entire payload even when no
transaction is ever signed. The first authenticated simulation already
contains the authority, contract address, entrypoint and serialized
arguments. A rejected simulation, missing reply or failed preparation
cannot take back that disclosure. Treat Torii as a recipient of every
argument, including private information in otherwise ordinary text.

[BrowserPreflight.lean](SoraSwap/BrowserPreflight.lean) follows the
`/api/call` branches in the [console](../scripts/serve_contract_console.py)
and [trader](../scripts/serve_trader_ui.py) through
`execute_detached_contract_call`, both `execute_upstream_request` adapters
and the common `proxy_torii_request` path. It covers the estimated
browser flow up to and including the preparation POST.

## Guarantees

* `blocked` excludes all modeled traffic when a classified request key
  at any depth holds a value other than null or empty text. This check
  also covers fields the browser handler would omit.
* `reads`, `visible` and `distinguish` recover the intent from either POST
  path and its compact UTF-8 body. Distinct intents yield distinct packets.
  The simulation uses a numeric top-level `gas_limit`. The preparation
  uses the [body codec](BODY_CODEC.md), a timestamp, a 900000 ms window
  and an authority fee with empty charge limits.
* `first` and `bounded` include the attempt for which no useful reply
  arrives. The first simulation requests 50000000 gas. At most 19 POST
  attempts occur through preparation, including retries. `phases_ok`
  agrees with every successful [estimate](SoraSwap/CallBudget.lean).
  Conversely, `preparation_requires` proves every preparation phase
  needs an accepted estimate at that gas limit on a prefix of the replies.
  `delivered` connects a successful [browser delivery](SoraSwap/BrowserSubmission.lean)
  to the exact preparation body, assuming its fee writer emits the
  projected empty quote.
* `protected_packet` rules out all classified credential names and
  `signature_b64`, `public_key_hex` and `transaction_payload_b64` at the
  top level. The decoded payload retains the recursive
  [credential policy](NESTED_DISCLOSURE.md). Nested user fields may
  still have names such as `signature_b64`. The name policy cannot
  detect secrets in free text, opaque values or unknown aliases.
* `authenticated` connects a successful HTTP signing run to the
  environment's authority, network, POST path, empty query and digest of
  these exact bytes. It proves the projected subprocess signing and
  verification checks and reconstructs all five canonical account headers.
  With the same public key, timestamp and nonce, `headers_iff` shows
  equality of those headers exactly when the released signatures agree.
  `other` constructs [signed history](SoraSwap/SignedCalls.lean) evidence
  that these authenticated packets are outside the transaction submission
  class. It derives the missing top-level signature check for preparation
  from the concrete codec. Simulation has a distinct path.

## Boundary

The trace starts with parsed, authorized estimated-call inputs and an
explicit credential check. It assumes successful local processing of each
attempt through the HTTP handoff. An earlier local failure, including
failure to sign HTTP headers, can leave only a prefix or no traffic.
A packet denotes bytes handed to the outbound transport. Delivery to a
peer, retry behavior below that handoff and peer interpretation lie
outside the proof.

The trace takes already decoded simulation replies in order. `none` in
a reply means the recognized out-of-gas fault. An empty suffix when
another simulation is needed denotes a lost, HTTP-failed or unusable
reply. Further supplied replies are ignored once processing stops.
The model assumes host validation and faithful decoding of response
fields, including code and ABI hashes, and natural-number clock values.
It inherits the [nested encoding assumptions](NESTED_DISCLOSURE.md)
about parsing, object keys, host lowercasing, sufficient reader depth,
scalar encodings and unmodified forwarding.

The [signer assumptions](PRIVACY.md) apply. In particular `Auth`
requires a bound scope and successful header construction. The proof
assumes host execution and leaves hash and signature security,
timing, subprocess isolation, logs and response channels outside its
scope. Account signatures are explicit releases. Basic authentication,
when configured, separately sends credentials to the configured upstream.
The header theorem covers only canonical account headers. Fixed-gas calls,
shell requests, other endpoints and transaction submission are separate.

## Offline checks

```sh
(cd formal && lake build SoraSwap.BrowserPreflight)
python3 -B scripts/check_browser_preflight.py
python3 -B -m unittest discover -s tests -p test_browser_preflight.py -v
```

The [checker](../scripts/check_browser_preflight.py) combines the
credential, simulation and canonical request checks with AST comparisons
of both adapters and checks of the projected body fields and routes.
[Tests](../tests/test_browser_preflight.py) run both POST handlers with a
synthetic signer, mocked HTTP headers and an in-memory opener. They compare
the path and exact bytes passed to the signer and transport against Lean,
including the maximum retry sequence, failures and nested escaping. They
also instantiate the authenticated preparation theorem with synthetic
key and tool fixtures and exercise drift controls. Source checks and
runtime samples leave the Python implementation outside the Lean kernel.
