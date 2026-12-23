<!-- SPDX-License-Identifier: Apache-2.0 -->
# Guarded ledger joins

[`SoraSwap.Comparison.LedgerJoin`](Comparison.lean) proves when a symbolic
join preserves the selected ledger, durable maps and facts in Kotodama's
Lean semantics. The proof is conditional on the shape of the actual term
table and fact lists. Its checked instance is a small synthetic table.
The [perpetuals results](BYTECODE.md) come from separate comparisons
of the public entrypoints and Lean replay of the generated certificates.

## What the proof checks

Fix a Kotodama model, environment and one table interpretation satisfying
`Fits`. For an ordered table, `fits_sem` supplies this interpretation.
Both arms and their join must refer to the same table.

* `state` selects the **whole** projection with one guard. It includes
  global principal balances, definition totals, NFT owners, the queue
  term and the presence, every payload leaf and scan position of each
  indexed durable map. The two arms must agree on the meaning, order
  and width of the columns. Each map uses `RemoveJoin.State`.
* `Select` checks a conditional node or a sound simplification. It
  permits equal arms, truth constants and swapping arms while removing
  a negation. For instance, a map can test `¬g` and the numeric queue
  can test `g` with reversed arms.
* `facts` proves equivalence to the selected arm's entire fact list.
  Each list starts with an identical prefix of the stated length.
  The merged list keeps that prefix once and appends the two guarded
  suffixes in order. The left suffix skips copies of the guard, the
  right suffix skips copies of its complement. Each remaining fact
  requires an implication. `implication` handles disjunction flattening,
  repeated IDs, truth and falsity, and empty or singleton results.
* `resume` proves equality for **any function of the projected state**,
  together with the truth values of the path and commit predicates.
  The predicates have separate prefix lengths and separate proofs.
  `branches` additionally requires the guard in the first path and its
  complement in the second. Under those hypotheses a joined observation
  holds exactly when it holds on at least one original arm. Set
  `requireCommit` to `false` for execution and `true` for a committed
  postcondition.

## Imported calls after a merge

In [Comparison.lean](Comparison.lean), `dispatch` concerns the ordinary
transfer and view flag. It proves that a successful conjunction of the
two flags allows the selected arm. `dispatch_control` shows why selecting
just one flag is a different rule.

[ImportHistory](SoraSwap/ImportHistory.lean) covers the full receiver
rule, including a child that changes state. For an exact execution the
verifier may dispatch if either of these conditions covers **all** the
arms of the history.

1. Every prior effect is an ordinary four-argument transfer or a view.
2. Every prior effect is a child call with the new receiver's symbolic
   address and authenticated code hash. An empty arm is allowed.

`meet_iff` characterizes the receiver summary after a join.
`empty_ordinary` rules out an empty summary with an unsupported history.
`gate` proves the exact disjunction above. With any prior mutation,
`after_mutation` forces the second condition across every selection.
The checker can conservatively decline a query even if some branch
combination is infeasible.

The history includes the full event label and arguments. A child label
binds a code hash and entrypoint ordinal. The typed leaves include the
address. A successful child extends the queue term even for a view.
A refused import carries the encoded binding and the prior queue
followed by the request arguments. `refused_iff` recovers the binding,
the full earlier history and the ordered inputs from universal agreement
on this key. `distinct` rules out matching a private refusal even when
the imported binding has an empty encoding.

`integer_queue` proves that two fixed histories agree as lists if their
folds from 1 agree for **every** integer accumulator function. For each
reference history, `recognize` constructs one such function. It advances
through matching effects, falls into an absorbing state at the first
mismatch and accepts exactly the complete reference. `retained` supplies
an interpretation distinguishing any omitted effect. No collision
assumption on a concrete digest is needed. `replay` then gives equal
observations from any deterministic host on the same history and request.

Applying this reasoning to the comparison requires faithful event labels
and typed leaves, fixed concrete histories independent of the chosen
encoding, and sufficient freedom to interpret every queue constructor
and the opening scalar in a model of the path. In particular, the proof
does not derive that freedom from the Kotodama exporter or from a single
numeric equality. The host must hold the same context and authorization
fixed, isolate caller storage, forbid reentry and compute provisional
child state and effects deterministically. Views must roll back. These
caller proofs do not certify the imported code or ledger admission.

[Source checks](../scripts/check_import_history.py) pin the reviewed
Iroha definitions for binding, history and receiver updates.
[Controls](../tests/test_import_history.py) compare 100 pairs of
branches with the two trace conditions, change call order, arguments and
identity fields, and reject missing prefixes and one-sided joins.
The digests flag source changes for review. They do not prove
correspondence between Rust and the Lean definitions.

## Checked controls

`Example.shape` instantiates both merges of fact lists, opposite guard
polarities in the map and scalar terms, and a one-leaf durable map.
`Example.outcome` computes the path, commit and queue observations for
every model. The execution path holds unconditionally. The left arm
commits precisely when its extra test holds and the right arm always
fails to commit. The two arms have different queue values.

* `inactive_control` gives a model in which requiring the unselected
  commit would discard a valid committed result.
* `path_control` gives a reachable execution with a failed commit.
  Using commit to discharge a fault on that execution would be unsound.
* `queue_control` changes just the queue to the other arm's value.
  Even equality of all the modeled maps cannot justify that substitution.

## Correspondence and remaining obligations

The source references below are relative to the sibling Iroha checkout.

* `crates/kotodama_lang/src/verify/state.rs` defines `State::merge`,
  `Durable::ite`, `SymMap::ite` and `Ledger::ite`. The proof requires the
  shared prefixes that the implementation slices by index. The map index
  must cover the required names common to both arms. Correct alignment,
  sorts, metadata and matching leaf lengths before the Rust zip are
  caller obligations.
* `crates/kotodama_verify/src/term.rs` constructs conditionals, negation
  and implications. The Lean relations describe sufficient output shapes.
  Relating real arena IDs, generated nodes and any exported table to
  those relations remains a separate step.
* `crates/kotodama_lang/src/verify/exec.rs` records the branch guard
  and marks in `branch` and `choose`. The source `goal` may use commit
  facts for a committed postcondition. In `verify/bytecode/compare.rs`,
  `returned` compares return values, durable effects and queue terms
  using path facts. Faults need their original execution prefixes.
  The proof gives no permission to drop a check, move it past a join
  or assume a later commit while checking an earlier instruction.

[Queue recovery](QUEUE_TRACE.md) gives a separate injectivity result
for ordered host effects in a specific interpretation of the Kotodama
table. It needs the original queue nodes and argument mappings, which
can disappear during simplification.

The queue and scan positions are interpreted scalar terms. Their
selection gives no injectivity theorem for instruction sequences or
scan histories. The principal projection omits fees and admission
charges. The theorem assumes neither conservation nor nonnegativity of
arbitrary arms. It does not verify the eligibility of a Rust join site,
VM control flow, gas, scratch memory, handles, locals, list cells,
durable scalar values, rollback, host ledger execution or fault coverage.
Any continuation that depends on those components needs additional
correspondence proofs.

## Short-circuit guards

The oracle check in the perpetuals lifecycle combines the mark price,
index price, oracle slot, slot order and freshness. In a flattened positive
conjunction, `ShortCircuit.suffix` recovers a consequent from a clause
when the entire guard follows it. The guard may be one node or a
conjunction of the complete suffix. `partial_control` gives a counterexample
with one missing guard.

`ShortCircuit.exclude` handles negative evidence when comparing failures.
A denial of a two-part conjunction and a proof of one part exclude the
other, including any member of a disjunction in its place. This assumes
the supplied premises are present and the nodes have the stated shapes.
The Rust candidate search checks membership in the current pair of
paths and the proof kernel still checks each proposed implication.

## Successful paths and deferred exits

The `Success` namespace in [Comparison.lean](Comparison.lean) treats
a positive comparison separately from `Grouped.Pair` for failures.
`Success.replay` requires each premise to occur on the source or VM
path. The merged list has no extra failure literal. `support` allows
a chain of clauses to supply a fact when the other alternatives have
proved complements. A supported conjunction supplies each member. A
supported negation of a disjunction supplies the complement of each
member under the checked opposite relation. `propagation` gives the positive implication for
the complete pair. The kernel checks the original premises selected
by the Rust search. An intermediate deduction never becomes a new
assumption.

`incompatible` rules out a pair only with a proof of falsehood from
those paths. `returns` permits that proof in place of checking each
component on the impossible pair. It requires coverage of every pair,
including pairs with different return values or operation queues.
`earlier` shows that a source outcome enabled by a full decision
sequence stays enabled after shortening that sequence in the model.
The comparison still requires the full VM path.
The verifier submits the contradiction for an excluded return pair to
the result obligations. Relying on the effect comparison requires the
complete report, including those result proofs.

The Rust regressions cover a missing clause, a missing guard, a
failure literal on the wrong pair and a refused call with a different
effect history. The Lean theorems assume faithful node tables, complete
outcome enumeration and the stated correspondence of the path facts.
They do not verify the Rust executor or the authenticated child host.

## Recheck

From the SoraSwap root, with the sibling checkout's Kotodama Lean
library built, run

```sh
comparison="$PWD/formal/Comparison.lean"
(
  cd ../iroha/formal/lean &&
  lake env lean -DwarningAsError=true "$comparison"
)
```

The existing axiom audit includes `LedgerJoin`, `ShortCircuit` and `Success` in the comparison
library and `SoraSwap.ImportHistory` in the main library. It
allows only `propext`, `Quot.sound` and `Classical.choice`.
