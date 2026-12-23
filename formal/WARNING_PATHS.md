# Console warning path disclosure

[WarningPaths](SoraSwap/WarningPaths.lean) models
`redact_local_warning_paths` in the [console](../scripts/serve_contract_console.py).
It supplies the two path scanners and POSIX basename operation to
[DiagnosticText](SoraSwap/DiagnosticText.lean). It also supplies the warning
encoder used in [SignerDiagnostics](SoraSwap/SignerDiagnostics.lean).

## What can be seen

The console first replaces literal path strings. The sibling checkout becomes
`../iroha`, the repository becomes its name, and the parent becomes `..`.
These replacements run in that order, anywhere in the string. A relative
suffix such as `config/project.toml` stays visible.

The next two passes recognize runtime paths and then local user paths. A
match cannot follow an ASCII letter, digit, colon or slash. It needs at least
one character after the root. The match consumes characters up to whitespace,
a double quote, comma, closing brace or closing square bracket. The callback
retains the final POSIX component, skipping empty and single-dot components.
When that component names a home directly under `/Users` or `/home`, the
callback replaces it with `[user]`. It preserves a double dot inside a
longer path. Neither callback consults the filesystem.

| Synthetic input | Output of the warning helper |
| --- | --- |
| `/tmp/a/session.log` | `[runtime-path]/session.log` |
| `/private/var/folders/b/session.log` | `[runtime-path]/session.log` |
| `/Users/example/private/site.toml` | `[local-path]/site.toml` |
| `/Users/example` | `[local-path]/[user]` |
| `/home/example/./` | `[local-path]/[user]` |
| `/tmp/shared room/name` | `[runtime-path]/shared room/name` |
| `file:///Users/example/private/site.toml` | `file:///Users/example/private/site.toml` |
| `/home/example/private/site.toml` | `[local-path]/site.toml` |

Filenames, query strings attached to a filename, unmatched path forms and
text after a delimiter can still contain
sensitive data. The config loader constructs its placeholder warnings from a
basename. Arbitrary warning and diagnostic strings need the stronger coverage
conditions below.

## Proven properties

* `selected_iff` characterizes the start of a match. `lossless` proves that
  the ordered matched spans and plain characters reconstruct the input.
  `home_hidden` proves that a fully matched bare home has a constant
  replacement. `basename_after` and `only_file` show that other selected paths ending
  in a nonempty, single-component filename other than a single dot reveal
  the class marker and that filename, independent of the directory.
* `aliases` proves equality of literal substitutions across different
  checkout prefixes given corresponding matches and identical unmatched
  characters. `relocated` uses an equal public repository name and checks
  the effect of the final parent substitution.
* `noninterference` uses the inputs to each pass **after earlier
  substitutions**. Its `Paired` certificate checks both actual match decisions
  at each step. Plain characters agree. Matched paths can differ in length
  and content as long as their visible names agree. The next lookbehind uses
  each original input separately. A chain of comparisons can cover edits
  protected by different passes.
* `snapshot` lifts the result to the public signer fields, allowing different
  secrets and different raw warning lists with corresponding protected
  edits. Authority, availability flags, config basename, metadata and
  serialization are held fixed. `publish` also handles loader failures with
  the same disclosed signer outcome. Other warnings added by the environment
  catalog are outside these theorems.
* `diagnostic` and `clipped` carry equality through the later diagnostic
  substitutions and 512-character clipping. The remaining regex passes
  use the same deterministic host scanner in both runs.

[The checker](../scripts/check_warning_paths.py) pins the reviewed fields,
patterns, substitutions, catalog override and Lean equations. It reuses
the signer and diagnostic source checks. [Offline tests](../tests/test_warning_paths.py)
compare the executable model with Python, exercise both signer displays,
cover boundary and disclosure examples, and reject changes to the source
and equations. The source-to-model translation, faithful POSIX checkout
paths, Python Unicode and regex semantics, ordinary builtin bindings and
serializer behavior remain trusted. The proof assumes Unicode scalar
strings and makes no claim about surrogate escapes or paths copied to
other public fields.
