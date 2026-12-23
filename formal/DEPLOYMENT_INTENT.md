# Local deployment checks before transaction signing

The estimated browser `/api/call` flows in the
[console](../scripts/serve_contract_console.py) and
[trader](../scripts/serve_trader_ui.py) omit the artifact override.
Before the console passes a signer configuration path to
[the native verifier](../tools/contract_deploy/src/call_intent.rs),
`verify_local_call_intent` must choose an artifact from the address,
prepared metadata, local deployments and [project manifest](../scripts/contract_toolchain.py).

[DeploymentIntent.lean](SoraSwap/DeploymentIntent.lean) covers that choice.

* `selected` characterizes success. Exactly one record in the environment
  directory must match the address. Its dotted key, filename, environment,
  code hash and ABI hash must pass. The selected project entry must agree
  on the key and alias. `Local.file` and `Local.owner` establish the
  source and artifact path checks and uniqueness in the project.
* `invariant` permits arbitrary reorderings of the deployment scan and
  project entries. `pinned` shows that a fixed directory and project
  cannot authorize different code or ABI hashes for the same address.
* `launch_scope` and `verified` cover the point at which the helper
  can receive the config path, even if it later fails. The initial
  account and environment match the signer, the prepared signing
  message equals the 32-byte transaction digest, the first expiry
  check passed, and all consumed simulations agree on the target
  and selected deployment hashes. `ambiguous` rules out invocation
  with zero or multiple address matches.
* `before_key` and `no_signature` require the actual local verification
  verdict to drive the existing [signing stages](PRIVACY.md). A failed
  selection blocks detached transaction signing. `delivered` connects
  the artifact code hash from Rust to the local record and simulations
  for the same [browser delivery](SoraSwap/BrowserSubmission.lean),
  including its signed address, entrypoint, signer account and network.

## Boundary

The projection starts after address parsing, permission checks and
environment selection. It assumes faithful JSON and TOML decoding into
the modeled types, a stable and complete local directory, accurate
resolved paths, suffixes and file tests, and successful dependency
resolution. Catalog order can vary. File existence for the artifact
itself is checked when Rust reads it. At selection Python checks the
resolved path under `artifacts/compiled` and its `.to` suffix.

`Source` states the handoff assumptions for one call. Python copies the
prepared code hash, Rust obtains its code hash from the artifact read
at the selected path, and the helper's observed verdict reaches the
signing gate. Equality of the two hashes follows from the extracted
native checks. The ABI hash agreement is among local records, simulations
and preparation. These results assume trusted local metadata, helper
selection and operation, stable file identity and the existing signing
assumptions. They do not prove that an artifact came from its named
source, identify live chain state, prevent file races or independently
derive the ABI hash from the binary.

The guarantee excludes explicit artifacts, shell alias resolution and
fixed-gas calls. An unsuccessful lookup can follow authenticated
[preflight requests](BROWSER_PREFLIGHT.md). Torii may already have
received all arguments and canonical HTTP signatures.

The separate [image evidence proof](IMAGE_EVIDENCE.md) adds the full compared file, the ABI descriptor in its header, the artifact reply and the signed request to this selection. It requires accurate records of the verifier result and the file bytes read during that verification.

## Offline checks

```sh
(cd formal && LEAN_NUM_THREADS=2 lake build SoraSwap.DeploymentIntent)
python3 -B scripts/check_deployment_intent.py
LEAN_NUM_THREADS=2 python3 -B -m unittest discover -s tests -p test_deployment_intent.py -v
```

The [source checker](../scripts/check_deployment_intent.py) checks the
address selector, manifest loader, default artifact, handoff and Lean
projection alongside the existing budget and native checks.
[Tests](../tests/test_deployment_intent.py) run both handlers over 28
synthetic catalog cases and compare path selection with Lean. They use
temporary local records, mocked Torii, helper and signer, a closed Lean
delivery witness, and negative controls for changed code, wrong network,
helper rejection and source drift.
