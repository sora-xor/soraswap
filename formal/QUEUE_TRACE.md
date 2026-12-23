<!-- SPDX-License-Identifier: Apache-2.0 -->
# From a Kotodama queue equation to ordered effects

[QueueTrace](Comparison.lean) gives a sufficient condition for using a
checked Kotodama equality to recover the exact sequence of effects.
It includes the first argument of each queue constructor, which carries
the preceding sequence. Each recovered event retains the constructor
symbol and all remaining argument values in order. Repeated identical
events remain separate.

## The model

The verifier in the sibling Iroha checkout uses the following operations
under `crates/kotodama_lang/src/verify/`.

* `state.rs` appends an effect with an integer function named by its
  label and arity. A new ledger starts with a queue variable.
* `builtins.rs` passes the queue to scope checks, child admission and
  child result computation. A successful child extends the queue,
  including when the child is a view.
* `bytecode/compare.rs` compares the source and machine queue terms on
  each return pair, except when a proved contradiction excludes the pair.

An arbitrary integer function can give the same answer for two different
histories. Kotodama's `Valid` quantifies over every model, so we can
instantiate it with a specific interpretation that distinguishes them.
`QueueTrace.model` uses unbounded integers to encode lists of events.
`unique` proves injectivity by encoding signed numerators, denominators,
argument lists, symbols and event lists. `recover` proves that every
encoded list decodes to the original. The encoding is a mathematical
construction. It gives no collision or confidentiality claim for an
on-chain hash or a stored receipt.

Supply an arbitrary initial history and deterministic host functions
for prefix-sensitive predicates and integer results. These functions
can inspect the entire decoded prefix including earlier views. The
remaining functions, constants and predicates retain the supplied
Kotodama interpretation apart from the designated opening variable.
`predicate` and `result` identify the actual prefix and arguments sent
to each designated reader. Both the path guards and later argument
values can depend on the host's answers.

## What a comparison needs

1. Fix an ordered Kotodama node table, classify its queue and host
   symbols and identify the opening queue. A `Trace` witnesses the
   exact table nodes for each append, including all its operand
   polynomials. It permits [guarded joins](LEDGER_JOIN.md) with the
   same simplifications as `LedgerJoin.Select`.
2. Relate each return pair to a valid obligation on that table. The
   premises must occur on those paths. The goal must be falsity or pass
   Kotodama's `eqLit` check for the difference of the two queue terms.
   A checked certificate supplies validity through `Kotodama.check_sound`.
3. Establish that both paths hold in the **same** interpretation and
   environment. `pairwise` excludes the contradiction case and uses
   `eqLit_diff` to obtain the equation. `encoding` and `equality`
   recover the exact ordered events, canceling any common initial
   history. `replay` applies this result to every enabled pair in the
   supplied lists. Every prefix gives equal results for any common
   deterministic host computation, and the suffixes agree.

`inputs` also covers equality of the prefix and remaining argument
values supplied to child refusal checks. The caller must separately
compare the binding and distinguish failure kinds.

## Checked example

The synthetic table in `QueueTrace.Example` includes an initial transfer,
an admitted child view and an optional second transfer. The view sees
the first transfer. The view's response determines the quantity
of the second transfer and whether to queue it. The response can depend
on an arbitrary earlier history.

`checked` checks an actual conditional certificate in the Kotodama
kernel. Given admission and a nonzero response, `paid` recovers both
transfers and the intervening view in order. `repeated` checks a host
that accepts the view only with the expected earlier history and
arguments. It yields two payments with identical operands on opposite
sides of the view. `missing_guard` exhibits
an admitted view returning zero. `rejected` proves that no certificate
can establish the same equation with only admission as a premise.
These statements concern queued events. Ledger admission depends on
separate checks, including the quantity and available funds.

## Reproduction and limits

The repository's `make verify-lean` workflow checks this file. With the
Iroha Kotodama Lean library already built, a direct check from SoraSwap
uses the sibling checkout's pinned toolchain.

```sh
comparison="$PWD/formal/Comparison.lean"
(
  cd ../iroha/formal/lean &&
  lake env lean -DwarningAsError=true "$comparison"
)
```

The [bytecode gate](../scripts/check_code_flow.py) checks the reviewed
Rust queue construction, nested calls, transfer scope and return comparison
for drift. The [local comparison reports](BYTECODE.md) alone do not provide the
table witnesses above. For example, identical terms can reduce to a
single truth node before export. That node carries no information
about which original terms were compared. Using the theorem on a real
return pair requires a faithful mapping of the original terms, event
labels, payloads and paths into a common table. The example supplies
those witnesses for its synthetic table only.

The theorem assumes the decoded labels and values faithfully represent
host requests, that the host and its initial state agree, and that the
selected paths describe the executions of interest in the constructed
model. It does not establish completeness of path enumeration, host
dispatch, ledger authorization, actual VM execution or equality of
executions in arbitrary interpretations that collapse queue values.
