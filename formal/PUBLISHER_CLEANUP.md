# Publisher credentials and cleanup

The [trader API publisher](../scripts/publish_trader_api_bundle.sh) can send
a manifest registration before it knows whether it can read the diagnostic
file, scan the reply or remove the key. A failed command or report does
**not** establish that the remote request had no effect. Verify the existing
registration and fee record before repeating an operation.

## Which outputs can leave the wrapper

All guarantees in this table apply to the original captured bytes entering
the next consumer. A fixed error can still be displayed. A command error can
carry useful diagnostics after a successful scan.

| Local event | SoraFS | SoraCloud binding |
| --- | --- | --- |
| Reading stderr fails, even after a prefix | Suppress both streams and fail | Clear both report fields and fail |
| First stderr cleanup fails | Suppress both streams and fail | Clear both report fields and fail |
| Credential scan fails | Suppress both streams and fail | Clear both report fields and fail |
| First signing-key cleanup fails | Skip the pin wait. A scanned diagnostic may already have been printed | The separate CLI config follows the next row |
| First materialized CLI config cleanup fails | Outside this command | Treat the inner command as failed. Scanned diagnostics may still enter the failure report |
| First binding-token cleanup fails | Outside this command | Clear both report fields and fail |
| All local checks succeed | Raw mode passes stdout only for a successful command. Submit can start the pin wait | Completion also needs a successful command and a parsed JSON object |

[PublisherDecision](SoraSwap/PublisherDecision.lean) computes the four local
decisions. [PublisherCapture](SoraSwap/PublisherCapture.lean) uses the
scanner's own key-file read to justify releasing a submit reply, including
on command failure. [PublisherReport](SoraSwap/PublisherReport.lean) checks
the internal raw consumer and final status. A failed binding takes precedence
over a degraded deployment or snapshot check. Printing a successful report
also requires successful report writing and explicit cleanup.

[PublisherTokenFile](SoraSwap/PublisherTokenFile.lean) proves that every
accepted visible-ASCII token, staged with LF, gives the same bytes to the
header parser and the same text to the output scanner. It derives this from
the UTF-8 byte bounds, the line reader and the trimming rules.
[PublisherBinding](SoraSwap/PublisherBinding.lean) excludes that token from
each contiguous part of the combined stream, both directly and after one
modeled escape decode. With the same public inputs, lengths, observations
and schedule, changing that token preserves the child arguments, scrubbed
environment and modeled file observations. The command itself receives the
token through the file.

## What removal means

The [shared helper](../scripts/common.sh) calls the existing
[owned file remover](../scripts/secure_client_config.py). On a failed return
it makes one more call for that same path, then returns failure even if the
second call succeeded. Each call reopens and checks the file independently.
It never falls back to removing an unchecked pathname.

[PublisherCleanup](SoraSwap/PublisherCleanup.lean) distinguishes authorization
to unlink, an effective unlink and the helper's return. A permitted call
requires a regular file with one link, mode `0600`, effective user ownership,
the original device and inode suffix, and equal before, descriptor and final
path samples. Matching the suffix alone is insufficient. The second check
can reject a replacement. An unlink can also succeed before a close error.

A missing name at the first stat or open is an acknowledged cleanup. **This
does not establish that the original object was unlinked.** The model
conservatively retains the original link until an observed removal. Persistent
failure can leave a private file. The shell emits a fixed warning when both
attempts fail. The warning can itself be captured by an outer wrapper.

[PublisherCustody](SoraSwap/PublisherCustody.lean) checks the two owner
reads and all subsequent cleanup visits. At every cut an unprivileged user
with a different uid cannot acquire access, read bytes or append to the file.
After removal and release of the last handle, later modeled actions cannot
read it. A different credential of the same length admits the same external
file observations for fixed public metadata and probes.
[PublisherConfig](SoraSwap/PublisherConfig.lean) proves the corresponding
result for arbitrary rendered CLI config bytes, with zero or one owner read.
It also connects inner cleanup failure to the binding report.

[PublisherExit](SoraSwap/PublisherExit.lean) covers the registered key,
token and config-set diagnostic paths. Earlier failures cannot skip a later
cleanup. The report directory is processed last. A second invocation sees
empty private path slots. The exit trap is a best effort on early abort.
The publisher explicitly consumes cleanup failures on the ordinary paths.

## Connection to asset operations

[PublisherAuthorization](SoraSwap/PublisherAuthorization.lean) binds an
observed manifest submission to the selected staged key, registration
authority, witness, signature and exact validated limits. For a faithfully
priced and reserved authority-paid transaction, each recorded account
hold satisfies the corresponding signed fee bound. This conclusion requires
no successful diagnostic scan, cleanup or visibility wait. A successful
wait additionally links the protected output to the signed statement used
by the [queue proofs](FEE_QUEUE.md). The registration's separate storage
transfer and the choice of a maximum acceptable quote remain outside this
fee ceiling.

[PublisherCases](SoraSwap/PublisherCases.lean) checks a two-component
`xor#universal` fee example totaling nine, a recovered cleanup that still
blocks the wait, a missing name, a replacement and an incomplete read.

## Reproduce locally

Run these commands from the repository root with the pinned Lean toolchain,
Python, zsh and jq. The focused checks use synthetic credentials and local
shell functions in place of network commands.

```sh
(cd formal && lake build && lake env lean -DwarningAsError=true Audit.lean)
python3 scripts/check_publisher_cleanup.py
python3 -m unittest discover -s tests -p 'test_publisher_cleanup.py'
python3 -m unittest discover -s tests -p 'test_publisher_vectors.py'
```

The [comparison](../scripts/check_publisher_cleanup.py) checks 192 decisions
against [PublisherVectors](PublisherVectors.lean). It also checks 128 cleanup
sequences, 24 report outcomes and 36 CLI status cases against
[PublisherExitVectors](PublisherExitVectors.lean). The latter use the CLI,
timeout and authority-fee wrappers and the canary's capture and cleanup
region. No public canary runs. The [file tests](../tests/test_publisher_cleanup.py)
exercise 25 cases with actual temporary files, synthetic command replies,
and injected failures including early aborts and a different inode at
the original name. These checks are part of `make verify-lean`.

### Assumptions and limits

The shell comparison uses reviewed source regions. Its fixtures supply command
results, successful staging for the decision table, scanner decisions, a valid
binding object and fixed public paths. The proofs assume faithful shell
capture and parsing, correct helper execution, stable uid and file identity,
truthful metadata, process exit or close releasing descriptors, and no
namespace race between the final stat and unlink. Inode reuse, other processes
of the same uid, unrecorded handles, termination before the helper returns
a pathname, crash recovery, physical erasure and memory disclosure remain
outside this result.

The scan applies to shell strings after command substitution and before
redaction, JSON parsing and rendering. Its conclusions use the
[credential coverage and decoding assumptions](PRIVACY.md#manifest-signing-and-fee-limits).
Separate CLI artifacts, service logs, secret copies in public inputs and
transport confidentiality require their own evidence. The Lean definitions
model the reviewed code. Source checks and finite comparisons detect drift,
without proving the semantics of zsh, Python, Rust, the kernel or a live node.
