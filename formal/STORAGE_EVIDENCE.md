# Checking payments against contract state

The two additional Lean release checks connect the [signed operation
receipts](OPERATIONS.md) to physical contract state. Both checks are local
and optional. A successful check has meaning only for the supplied
execution and independently authenticated opening.

| Check | What Lean reconstructs |
| --- | --- |
| [NativeStateEvidence.release](NativeStateEvidence.lean) | The operation-indexed amount table and stored scalar observations. The control inputs are limited to four named host values. |
| [NativeStateCatalog.release](NativeStateCatalog.lean) | The same inputs plus the shared account, asset and typed map lookups used to resolve principals. |

`make verify-lean` instantiates both implications for the generated route
table and source bindings as `nativeStateEvidence` and `nativeStateCatalog`.
The existing signed release can still be evaluated with externally supplied
state. These stronger conditions apply only to the corresponding new releases.

## From the opening to a payment

1. Supply a trusted accumulated contract-state root and the complete private
   call history for the interval. The root must cover the state immediately
   before the first call. An execution-witness root or a root copied from
   the proof itself cannot establish that fact.
2. [StateHistory](SoraSwap/StateHistory.lean) retains each successful
   invocation, even if it has no principal operations. A state-only call
   requires a matching tagged request, an empty selector list and zero
   payment markers. The `ordered` theorem recovers exactly the existing
   posted history by removing the empty batches. Every nonempty batch
   needs a unique approval, the same complete ticket and one marker
   per operation. Tickets cannot repeat within an interval.
3. [StateJournal](SoraSwap/StateJournal.lean) replays GET, HAS, LEN, SET
   and DELETE in order across calls. Keys need opening proofs exactly
   when a query precedes the first local write. The list is fixed in
   first-query order without duplicates. The replay distinguishes a
   missing proof, a proven absence, a tombstone and a present empty
   payload. [StateReplay](SoraSwap/StateReplay.lean) proves sufficiency
   of that set and shows how an accepted false replay implies a hash
   collision on the proof and lookup paths.
4. [StateCompare](SoraSwap/StateCompare.lean) permits a full GET or a
   negative HAS before the identified payment. SET and DELETE update the
   image but cannot act as reads. All candidate reads of that physical
   key up to the payment must agree, including across earlier payments
   in that call. This accepts a read followed by a reset, and refuses a
   choice between conflicting observations. A genuine loop that observes
   different values for the same key can therefore be outside this check.
5. [StateReading](SoraSwap/StateReading.lean) receives a selector with
   a zero-based payment index, label, optional typed key and event number.
   It derives the result from the stored bytes. Different fields used from
   the same record for a payment must use the same event. An absent key can
   supply a default only if the [amount calculation](AMOUNT_READS.md)
   explicitly permits it. A missing selection cannot supply a default.
6. The additional [catalog check](SoraSwap/StateCatalog.lean) obtains
   principal identifiers and indirect map keys from those same opening
   proofs. `stable_iff` proves that a shared cell holds its opening value
   at **every prefix with a payment still to come**. A change followed by
   restoration before a payment fails. A change after the final payment
   is allowed. A key first written locally has no opening proof. A series
   requiring such a principal, or one that changes earlier, needs separate
   authenticated intervals or a more detailed model.

## Why an opening binds a value

[StateRoot](SoraSwap/StateRoot.lean) uses Iroha's domain separators,
marked BLAKE2b-256, little-endian counts and branch indices. A prefix
is raw data. [StateTree](SoraSwap/StateTree.lean) reconstructs a leaf
and its branches using MSB-first directions. [StatePoint](SoraSwap/StatePoint.lean)
checks the version, exact query, entry count, proof depth, strictly increasing
split bits, canonical prefixes and root. The [local adapter](SoraSwap/StateOpening.lean)
rejects split bits at least 256 before narrowing to a byte.

[StateIndex.authenticated](SoraSwap/StateIndex.lean) connects the answer
to membership or absence in the complete entry list of a well-formed tree.
It proves distinct hashed keys and relates the terminal lookup to stopping
early at a mismatched prefix. `StateIndex.journal` gives the converse
for locally constructed paths, subject to the size bounds and no key
alias at the queried paths. The tree must represent the authenticated
state, have fewer than 2^64 leaves and satisfy the compressed-trie
invariant. Construction of that invariant by the Rust update routines
remains a correspondence assumption.

The soundness result is conditional on the absence of collisions between
the finite checked frames and actual paths. `StatePoint.discrepancy`
exhibits two different preimages if a verified value differs from the
lookup. The underlying digests are equal or differ only in the low bit
that Iroha marks. This leaves the cryptographic assumption explicit.

For a missing key, the local producer uses an empty tree or a neighboring
leaf with a different key hash and the same branch decisions. It supplies
only the two terminal hashes for that neighbor. Iroha's V1 inclusion API
returns proofs for present values. A missing RPC result cannot serve as
the local absence witness. Lean starts with decoded typed steps. The
Norito wire decoder, provenance of the tree and finality remain trusted.

## Physical keys and records

The [layout generator](../scripts/state_layout.py) reads all 20 contract
sources and reproduces 603 typed state declarations. Four byte strings
and two byte-keyed maps are excluded from this value language.
[StateCell](SoraSwap/StateCell.lean) reconstructs the scoped key from
the deployed address string, declared field and, for maps, the lowercase
hex of the exact typed KRV1 key. `unique_path` proves injectivity at a
fixed address, field and declared key kind.

[StateRecord](SoraSwap/StateRecord.lean) constructs KSV1 schemas for scalar
values, fee pots and `DlmmPool::Position`. It checks KRV1 by re-encoding
the whole frame with the schema hash, atom count, lengths and checksum.
`projected_all` checks every pointer against its declared kind before
selecting a field. The contract-state inclusion limit is 1 MiB and a
projected VM value must also fit 512 KiB. The identifier profile, network
discriminant, identifiers supported by the existing codecs and deployed
schema correspondence are part of the check's scope.

## Host and privacy boundary

The sibling Iroha implementation in
`crates/iroha_core/src/smartcontracts/ivm/host/point_state.rs` adds
`CoreHostImpl::verify_point_state`. A trusted local caller supplies
the bound host, prepared code, gas limit and expectations. The host
checks the code binding, precharges arguments and runs the entrypoint
once. It compares physical point events while borrowing actual values.
It returns a boolean. The comparator keeps no copy of the actual trace.
A failed comparison cannot be reversed. Unsupported scans, counts,
batches and nested rollbacks, including nested views, reject the run.
A payment marker records admission of a principal instruction to the
queue. Its amount, sender, recipient and final ledger effects require the
separate signed operation proof.

`Anchor.actual` represents the independently compared history in the Lean
model. Connecting the local Rust success to the exact ticket, code,
arguments, entrypoint, caller, opening, controls and committed instructions
remains a trusted step. The repository does not collect a live anchor
or infer one from an untrusted file. All intervening state effects must
be represented. Hiding a state-only call outside the supplied history
would break that assumption.

The [disclosure theorems](PRIVACY.md#private-contract-state-proofs)
describe the released records and verdict. Protect the private inputs,
including paths, values and proofs. Positive HAS and LEN can require a
full value in a local opening. The key list is minimal, the value disclosure
to the trusted checker can be larger. A comparison oracle exposed to
untrusted callers could confirm guesses. There is no public endpoint.

The caller still supplies the address-to-contract registry, imported
addresses, subjects, identifier interpretation and asset scales. Indexed
controls are limited to `context::block_height()`, `trigger.escrow_id`,
`scan.position_id` and `scan.twamm_slot`. The proof does not establish
source-level data flow, the truth of a trigger or scan, branch reachability,
or compiler and host equivalence. The remaining product state, venue and
policy assumptions in [AMOUNTS.md](AMOUNTS.md) continue to apply.

The [combined audit](IMAGE_EVIDENCE.md#deriving-payment-inputs) derives
the registry and imports from the capture. It obtains all four controls
from the product window and its preceding paid calls. It also connects
the slot of each TWAMM fill to the typed order name in this journal.
The initial product books, manager clocks and host events remain trusted.

## Reproduction

Run these checks from the SoraSwap root with the matching sibling checkout.

```sh
python3 -B scripts/state_layout.py
python3 -B scripts/check_state_evidence.py ../iroha
python3 -B -m unittest discover -s tests -p 'test_state_evidence.py'
(cd formal && lake build SoraSwap.StateClaim SoraSwap.StateReplay)
make verify-lean
```

After reviewing a deliberate layout change, regenerate with
`python3 -B scripts/state_layout.py --write` and inspect the diff.
The guard checks selected Rust functions and the reviewed Lean modules.
A source digest detects changes. It cannot prove the source-to-binary
or source-to-model correspondence.

The [Rust fixture generator](../scripts/state_point_vectors.rs) contains
a Bash recipe using an existing consistent set of Iroha debug libraries.
Save its stdout under a new temporary directory and pass the file to
`python3 -B scripts/check_state_evidence.py ../iroha --vectors FILE`.
It compiles a synthetic map write, compares its VM path and bytes,
constructs the singleton and two-entry proofs and checks the Rust decoder.
For all compiled artifacts from the manifest, run
`python3 -B scripts/state_layout.py --compiled-reader PATH_TO_GENERATOR`
with that locally built executable. It prepares the compiled artifacts and
hashes each embedded key and value schema. [StateInventory](StateInventory.lean)
computes the corresponding Lean digests. The comparison rejects added,
missing, duplicate or changed fields, including changes to the six
explicit exclusions.

The [kernel examples](SoraSwap/StateExamples.lean) reproduce the fixture bytes.
[StateClaim](SoraSwap/StateClaim.lean) checks all four operands of the
real `push_claim` payment site against a synthetic four-key state tree.
[NativeStateExample](NativeStateExample.lean) proves acceptance for a
synthetic signed reserve example with a payment marker and no indexed
amount reads under the first check. None of these fixtures is live evidence.

### Reproducing the comparison with multiple cached builds

This recipe selects the libraries from one offline Cargo build, checks the
vectors, then compares all manifest artifacts. Run it from the SoraSwap
root after `scripts/compile_contracts.sh` with the sibling Iroha checkout
in `../iroha`. The temporary directory holds public fixtures only.

```sh
python3 -B - <<'PY'
from pathlib import Path
import json
import subprocess
import sys
import tempfile

root = Path("../iroha").resolve()
Path("tmp").mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(prefix="state-check.", dir="tmp") as tmp:
    libs = {k: set() for k in (
        "hex iroha_allocation iroha_crypto iroha_data_model iroha_model_base "
        "iroha_primitives ivm ivm_abi kotodama_lang norito"
    ).split()}
    build = ["cargo", "test", "--offline", "--locked", "-p", "iroha_core",
             "--lib", "--no-run", "--message-format=json"]
    for line in subprocess.check_output(build, cwd=root).splitlines():
        row = json.loads(line)
        if row["reason"] == "compiler-artifact" and row["target"]["name"] in libs:
            libs[row["target"]["name"]].update(
                Path(p) for p in row["filenames"] if p.endswith(".rlib"))
    rustc = subprocess.check_output(["rustup", "which", "rustc"], cwd=root, text=True).strip()
    reader = Path(tmp).resolve() / "generate"
    args = [rustc, "--edition", "2024", "scripts/state_point_vectors.rs", "-o", reader]
    for name, paths in libs.items():
        [lib] = paths
        args.extend(["-L", f"dependency={lib.parent}", "--extern", f"{name}={lib}"])
    subprocess.run(args, check=True)
    vectors = reader.with_name("vectors.txt")
    vectors.write_bytes(subprocess.check_output([reader]))
    subprocess.run([sys.executable, "-B", "scripts/check_state_evidence.py",
                    root, "--vectors", vectors], check=True)
    subprocess.run([sys.executable, "-B", "scripts/state_layout.py",
                    "--compiled-reader", reader], check=True)
PY
```
