# Diagnostic text and shell errors

[DiagnosticText.lean](SoraSwap/DiagnosticText.lean) models
[`redact_diagnostic_text`](../scripts/serve_contract_console.py) and its
two direct consumers. The policy applies to text after formatting.
[Structured JSON redaction and access logs](PRIVACY.md) use separate rules.

## Guarantee

The shell rejects duplicate JSON fields at any object depth with one fixed
message. For an unsupported field the message keeps the operation and, for
a batch item, its index. Missing names come only from the expected schema.
The [RequestFields proofs](SoraSwap/DiagnosticText.lean) give identical
diagnostics when rejected names and values change at a fixed validation
step with the same missing fields. The rejection trace has exit status 1,
empty stdout, zero signer loads and zero dispatches. This assumes the JSON
decoder supplies every object's key list and the earlier checks reach the
same step. The checker pins those paths through the shell error handler.
The [shell tests](../tests/test_current_torii_contract.py) use synthetic
input, including nested duplicates, control characters and Unicode keys.

The model first substitutes the Iroha directory, repository and parent
paths in order. It then runs seven regex passes over successive strings.
Matched paths retain the visible name given by [the path rules](WARNING_PATHS.md).
Bare user homes receive a constant marker. URI credentials, matched
authorization credentials and query values receive a constant marker. Assignments
and CLI flags consult the console's 13 normalized key names. For six
common words, a whitespace separator alone leaves the assignment visible.
An unquoted authorization key has an exception for scheme words. The
assignment pass preserves `Bearer` after stripping surrounding quotes,
and preserves unquoted `Basic`.

The preceding scheme pass (`Pass.bearer`) matches Bearer tokens and
case-insensitive Basic credentials in explicit `Authorization` or
`Proxy-Authorization` contexts. It handles spaces and tabs, quoted
fields and values, and CLI spelling. For example, `Proxy-Authorization:
Basic dGVzdDph` becomes `Proxy-Authorization: Basic [redacted]`. The
Basic matcher does not cross a line break to look for a missing value.
Standalone `Basic prose` remains visible. The `authorization` theorem
proves that changing one matched credential leaves the whole output
unchanged when the surrounding captures and text agree.

`quoted_assignment` and `flag_capture` prove replacement of the entire
matched value for sensitive quoted keys with a colon or equals sign
and for classified flags. The diagnostic matcher accepts paired
single or double quotes around a key from its assignment vocabulary.
It consumes quoted values through the matching delimiter, including
multiline text and escaped pairs. Without a closing quote it consumes
the remaining diagnostic. Disjoint runs and possessive repetition keep
the quoted scan linear. The CLI matcher checks the existing flag length
limit and filters classified names before consuming a quoted argument,
so an unrelated public flag cannot suppress a later sensitive flag.

`Aligned` requires identical gaps and public parts of the match. Values
may differ in length and content when **both** replacement decisions mask
them. Path changes must keep the visible name. `replacements` proves equality
of every output fragment in order. `noninterference` lifts that result to
the whole diagnostic, including all later passes. The alignment premise
applies to the actual intermediate strings after earlier substitutions.
A chain of edits can use different passes for different fields.

* `health` covers the ordered preflight health issue lines. Null and empty
  entries are skipped. The theorem assumes the same skip decisions and
  the string values produced by Python for the remaining entries.
* The shell accepts only four exact code labels from the detached call
  flow. These are `contract_call_detached_signing_failed`,
  `contract_call_simulation_failed`, `contract_call_submission_failed`
  and `invalid_contract_call_submission_response`. The `public_iff` theorem
  characterizes the accepted strings. The `recognized` theorem shows that
  a test for any of those labels gives the same answer before and after
  filtering. The `rejected_code` theorem shows that every other string
  produces the same report as a missing code. The filter acts on the
  result's code after extraction. It cannot tell whether an allowed label
  originated locally or in a remote reply.
* `reconcile` covers a transport failure after a signed submission in
  [`_successful_response`](../scripts/current_torii_contract.py). When the
  local submission failure code and attempted hash are present without an
  upstream status, the message contains only a fixed instruction and the
  local hash. Arbitrary diagnostics cannot change it. The result agrees
  with the [shell retry decision](PRIVACY.md#shell-submission-failures).
* `selected_field` and `report_variants` cover the other failures. Ordinary
  HTTP failures and submissions with an HTTP status select the nested error message,
  outer message or result error by Python truthiness. A selected non-string
  contributes no diagnostic. A detached signing failure without an attempted
  hash uses the result error directly as input to redaction, with a fixed
  fallback for non-strings. Only the selected strings must be protected
  variants. The `report_public` theorem also allows different codes
  whenever their filtered labels agree. The `bounded` and `detached_bound`
  theorems limit the diagnostic content
  to 512 characters **after** replacement. The surrounding message and
  preflight issue lines have no such bound.

## Limits

The host supplies the real nonoverlapping regex partitions and unchanged
gaps at each pass, filesystem names, Python string conversion, JSON
lookups and non-string truthiness. The model assumes compatible Unicode
lowercasing and character boundaries. The context, HTTP status and its
presence, and attempted transaction hash are fixed public inputs. Their
contents, raw result fields, other exception or logging paths and
untrusted code are outside the guarantee.

`unmatched` proves that a string surviving the path substitutions and
getting no matches stays visible. For example, `secret word` stays
visible. The diagnostic `{"private_key":"sample"}` becomes
`{"private_key":[redacted]}` and `--token "two words"` becomes
`--token [redacted]`. The result is display text. JSON parsing, escaped
key names, nested objects and shell concatenation are outside the model.
Unquoted values can end at whitespace. An earlier assignment match can
also absorb a public query suffix. No general secrecy guarantee follows
for text outside classified captures.

[The checker](../scripts/check_diagnostic_text.py) pins the reviewed Python
patterns, callbacks and consumers, verifies imports and selected Lean
definitions, and compares key names with the extracted policy.
[Offline tests](../tests/test_diagnostic_text.py) record intermediate
matches for synthetic messages and compare Lean with the actual Python
output, clipping and error formatting. They also exercise raw upstream
codes from nested and outer JSON, missing credentials, mixed-case
headers, precedence, source drift and a kernel witness with edits at
two different passes.

```sh
(cd formal && LEAN_NUM_THREADS=2 lake build SoraSwap.DiagnosticText)
python3 -B scripts/check_diagnostic_text.py
LEAN_NUM_THREADS=2 python3 -B tests/test_diagnostic_text.py
python3 -B -m unittest discover -s tests -p test_contract_console.py -k redact -k preflight_health_issues
```
