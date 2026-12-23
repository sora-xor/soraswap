# Browser storage histories

The [trader](../ui/trader/app.js) keeps all unresolved trades under **one shared
session storage key**. A switch of account or network changes which reminders
match the current session. It does not erase another session's records. The
UI's general pending-trades warning can reflect activity in other sessions.

[StorageHistory.lean](SoraSwap/StorageHistory.lean) covers finite sequences of
successful operations in one tab. It uses the storage names, receipt fields
and scope components in [PrivacySource.lean](SoraSwap/PrivacySource.lean),
the pending projection in [Privacy.lean](SoraSwap/Privacy.lean) and the
writes and reset sequences in [Persistence.lean](SoraSwap/Persistence.lean).
All theorem names below are in `SoraSwap.StorageHistory`.

## Selecting a session

`key_eq` requires equality of all four encoded values in `tradeScope()` for
two scopes to match. These values are the environment name, chain fingerprint's
chain field, Torii URL and trimmed authority. Two people using identical
values share a scope. Missing components can produce identical JSON nulls.
A change elsewhere in the network configuration can leave this tuple unchanged.

A `select` event picks a scope. A `save` event supplies its complete updated
list of receipts, including any resolved receipts. The session supplies the
scope of every receipt. Replacing an existing session keeps its place in map
iteration order. The model retains an empty session even when storage has no
record for it. `flatten` proves that packing the ordered map gives exactly
the existing pending projection over its receipts. Only unresolved receipts
survive, with their label and either hash or submission start time. An empty
projection removes the tab key.

| Theorem | Result |
| --- | --- |
| `projection` | Filtering by a fixed scope gives the exact ordered list from its last save or a later trader clear. Without either, the original list remains. Duplicates retain their multiplicity. |
| `persisted` | The same result holds for records decoded from the actual modeled tab key. |
| `separated` | Two histories with the same initial reminders for a scope and the same sequence of its projected writes and global trader clears give it identical reminders. Other sessions, selection changes and preference writes can differ. |
| `after_clear` | Starting from any state, a reminder is present after a trader clear and a suffix of events exactly when a subsequent matching save contains the corresponding unresolved receipt and no later matching save or trader clear intervenes. |
| `hidden` | Applying an arbitrary replacement function to omitted receipt fields in the initial sessions and every save leaves the entire resulting store unchanged. The initial storage bytes, selected fields, truthiness flags, choices and other writes are fixed. |

`persisted` and `separated` start with the tab and in-memory projection in sync.
This holds for an empty tab with no sessions, and immediately after any
successful save or trader clear. `synced` preserves it through a history.
The decoded results assume a faithful round trip for each final nonempty
list. `after_clear` needs this round trip but places no condition on the old
tab. `projection` and `hidden` require no decoder.

## Comparing every write in two histories

`raw` proves that two histories produce identical `observations`. Each
event includes the ordered slot names and raw values written or removed,
the starting store and the store after each individual operation. The
theorem also gives equality of the stores returned by `run` for every
event prefix. This covers a save immediately followed by a clear and the
intermediate state between the two console reset passes.

* `Agree` requires the same initial storage contents, selection and ordered
  session scopes, including sessions with no pending reminders. Each pair
  of initial sessions must agree on its `visible` list.
* `Aligned` pairs up events in order. For each save, `Related` compares
  only the ordered list of unresolved reminders before encoding. Each
  reminder keeps its label and either its hash or, if unhashed, its start
  time. Every save can independently vary other fields, change timestamps
  on hashed receipts, and insert, edit or remove resolved receipts.
* The runs make the same selections and trader clears. Preference and
  console writes must agree on the expressions actually used. A full
  console reset must agree on the old bookmarks and proof lookups because
  the first pass still writes them.

Both runs use the same deterministic encoder. The proof derives equality
of the packed rows from these inputs. It needs no decoder, encoding
injectivity or initial agreement between the tab and the session map.
It covers the modeled storage contents and operations, excluding such
observations as processing time or the number of in-memory receipts.

## Clearing stored data

Preference writes and selections are separate events. The three trader
preferences can retain a selected environment, an authority map indexed by
environment name and live mode. Console writes take all four serialized
collections. These persistent keys are shared within their storage origin.

* `trader_cleared` starts with any two histories. A successful trader clear
  empties the session map and removes the tab key and all three preferences.
  Given the same new selection and subsequent events, both histories agree
  on the selected scope, sessions and every trader key.
* `console_cleared` covers both passes of a full operator reset. Even when
  the earlier bookmarks and lookup histories differ, the four console keys
  agree after the reset and the same subsequent events.
* `separate_clears` proves each reset leaves the other app's keys untouched.
  Clearing only the console's recent history and statuses is a partial reset.

Further writes can repopulate storage, including with data supplied again
from outside this history. The proofs assume uninterrupted successful writes,
ordinary JSON values, faithful scope encoding, accurate session and event
inputs and serial execution. A completion for a previously captured session
must be modeled under that scope. The model does not check how the browser
schedules callbacks, validates receipts on reload or chooses its defaults.
The JavaScript loader can drop invalid receipts or replace an unknown label.
The scope result concerns matching stored reminders before those checks.

These theorems give no protection against a script reading the shared key,
a copied credential in a public field, malicious preexisting data, another
tab, failed storage operations or storage outside the model. They do not
prove physical erasure, user authentication or transaction finality.

## Offline checks

Run from the repository root.

```sh
(cd formal && lake build SoraSwap.StorageHistory)
python3 -B -m unittest discover -s tests -p 'test_storage_history.py' -v
```

[The tests](../tests/test_storage_history.py) run the trader's actual scope,
persistence, load and reset helpers against synthetic in-memory storage.
Lean checks each prefix of a 22-event history against the resulting ordered
rows, tab writes and selected valid reminders after reload. The fixture
changes each scope component independently, repeats writes and clears,
and includes duplicate and resolved receipts. A paired JavaScript history
checks the exact session storage strings and write log after independent
edits. Lean examples check the two-run theorem, a visible label change
erased by the next clear, and lookup contents after each console reset pass.
Separate kernel examples
exercise the two clear operations and two histories in which the raw tab
differs while one user's view agrees. The examples use a two-value codec
for those concrete snapshots. [The existing source checks](../scripts/check_privacy.py)
cover selected write and reset expressions. The examples exercise a finite
set of JavaScript paths and do not establish full implementation equivalence.
