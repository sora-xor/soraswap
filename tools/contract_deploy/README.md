# Native contract deployment

`soraswap-contract-deploy` is the repository's command boundary for the current
`iroha_contract_deploy::DeploymentService`. Native Iroha owns artifact admission,
fee quotes, signing, durable journals, exact transaction recovery and readback.
This tool does not construct deployment transactions or translate old receipts.

Build with `tools/contract_deploy/build.sh "$SORASWAP_IROHA_ROOT"`. The build uses
the selected workspace's dependencies, Cargo lock and source patches. Python 3.11
or later is required; `SORASWAP_PYTHON` can select it. `build.sh ... test` runs the
offline command-boundary tests. Generated Cargo files remain under `tmp/`.

```
soraswap-contract-deploy contract-rejection --config client.toml < rejection.json
soraswap-contract-deploy asset-id --config client.toml \
  --domain issuer.universal --name sale_token
soraswap-contract-deploy domain-intent --config client.toml \
  --domain dlmm.universal --policy current-domain-policy.json
soraswap-contract-deploy prepare --config client.toml --artifact pool.to \
  --alias dlmm_pool::dlmm.universal --fee-payment fee.json --journal /absolute/new-journal
soraswap-contract-deploy deploy --config client.toml --artifact pool.to \
  --alias dlmm_pool::dlmm.universal --fee-payment fee.json --journal /absolute/new-journal
soraswap-contract-deploy resume --config client.toml --journal /absolute/existing-journal
soraswap-contract-deploy inspect --config client.toml --journal /absolute/existing-journal
```

`prepare` performs authenticated reads and fee quotes, signs the exact native
plan and persists it without dispatch. `deploy` prepares and dispatches a new
plan. Both require a new journal directory. `resume` authenticates the retained
plan and recovers its original hashes; it accepts no replacement artifact,
alias or fee intent. `inspect` authenticates the retained preflight locally and
performs no network requests. The private client file is the only source of
identity and signing configuration; process environment never overrides it.
Fee JSON is a canonical `FeePaymentIntent` with an explicit gas bound.

`verify-call --config client.toml --artifact pool.to` reads one binary frame from stdin. Rebuild the helper and update the caller together. A plain JSON document is no longer accepted.

| Bytes | Contents |
| --- | --- |
| 0–3 | Little-endian unsigned 32-bit length of the following JSON in bytes |
| Next 0–2,097,152 | UTF-8 JSON call object with the selected fee, timing, artifact hash, argument digest and signing message. An empty prefix fails JSON decoding. |
| Remaining 1–16,777,216 | Raw prepared transaction payload through EOF, including any zero bytes. No newline or base64 wrapper. |

The caller decodes the canonical base64 payload before writing the frame. The helper uses the local artifact and client identity to reconstruct the native transaction. It requires the entire suffix to equal `builder.encode_payload()` and also checks both digests. Treat stdin as sensitive. Avoid logging it or passing it in command arguments.

Success prints one JSON object with exactly two fields. `network_id` is the canonical network used to build the transaction, including when loaded from `network_id_file`. `tx_hash_hex` is its lowercase transaction hash. The console, trader and shell require the network to match the signer selected at startup before transaction signing. They reject a bare hash from an older helper. They compare both admission hashes to `tx_hash_hex` before tracking finality.

`contract-rejection` decodes a rejection offline. The caller must first validate
the committed transaction and its output from the current CLI. Pass a JSON object
of at most 2 MiB on stdin with exactly two fields. Set `kind` to the output kind
and `reason` to the unchanged base64 string from the result's `Err` field.
`network` and `network_with_lifecycle` use the native `TransactionRejectionReason`
schema. `c10` uses `TransactionRejectionReasonC10V1`. Only a
`Validation(ContractRejected(...))` result prints the native `ContractRejection`
JSON with its contract identity, error type, schema hash, name, code and optional
message. A mismatched schema or any other failure exits nonzero. The caller
must compare the returned error with the expected contract and variant.

`domain-intent` runs offline and emits the native `AliasSetupPlanRequestV1`.
It uses Iroha's `quote_lease_price` against the selected current domain policy,
pins its exact one-year rent, payment asset and policy version, and sets the
deadline from the client configuration's `transaction_ttl`. Bootstrap passes
that intent through `iroha app alias setup plan` and applies only the resulting
verified native instruction vector. Plans and exact domain readback stay under
`tmp/alias-setup/`; failures do not trigger an alternate registration route.

`asset-id` also runs offline and emits the canonical `AssetDefinitionId` JSON
string derived by the native model from the explicit domain and name. Smoke uses
it for a fresh token identifier under the exact deployed factory's dedicated
issuance domain. That domain is transferred to the factory subject and checked
before token creation; deployment-alias domains retain their existing owner.

The authority must hold `CanManageAccountAlias` for the exact alias or its
applicable parent domain. Domain ownership alone does not satisfy deployment
preflight. `bootstrap_assets.sh` acquires missing contract namespaces through SNS,
checks ownership, and grants the matching domain scope. Existing exact or domain
grants are used as provisioned. Production operator grants remain a provisioning
prerequisite; bootstrap does not self-grant them.
Module namespaces with word separators use `batch-amm.universal` and
`dlmm-hooks.universal`, matching the current domain policy. Runtime probes use
unique aliases inside `soraswap.universal`.

Successful deployment commands print one JSON document with `preflight`, `receipt`
and `journal`. `prepare` and `inspect` return `receipt: null`. `deploy` and `resume`
return the canonical native receipt after exact `Applied` commit evidence and
authenticated alias/artifact readback. Failure prints a diagnostic to stderr,
returns nonzero and retains the journal; an unresolved attempt requires resume.

Consumers read deployment identity from `receipt.contract_address`,
`receipt.contract_subject_account`, `receipt.contract_alias`, `receipt.code_hash`,
`receipt.abi_hash`, `receipt.network_id`, `receipt.chain_id` and
`receipt.chain_discriminant`. Atomic commit evidence is `receipt.commit` with
`hash`, `terminal_kind`, `block_height`, `scope`, `resolved_from` and optional
native `charge`; `receipt.stages` holds each native stage's evidence. Require
`terminal_kind == "Applied"`, `scope == "global"`, `resolved_from == "state"`
and `stored_artifact_matches == true`. Readback provenance is
`readback_block_height` and `readback_block_hash`. The planned nonce and previous
alias binding live in `preflight.deploy_nonce` and
`preflight.previous_contract_address`. The full fee review is
`preflight.fee_quotes`, bound to `preflight.transaction_hashes`.

The receipt proves deployment only. Initialization and declared instance
permissions remain separate native operations; no successful lifecycle or
permission grant is inferred from a deployment receipt.
