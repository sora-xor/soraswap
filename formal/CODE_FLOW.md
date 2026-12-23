<!-- SPDX-License-Identifier: Apache-2.0 -->
# Historical asset operations in compiled instructions

The [C10 instruction check](CODE_C10.md) applies to current builds. The measurements and instruction format below describe the retired engine.

The [instruction checker](../scripts/check_code_flow.py) answers two
questions about the baseline V1 files used for [local bytecode
comparison](BYTECODE.md).

* Which public methods have a static path to a principal write or an
  external call, counting both arms of a conditional?
* If a modeled execution reaches such a host instruction, what
  permissions does its public root have?

The checked local build contains 20 files, 370 entrypoints and 107,645
four-byte instructions. The following counts distinguish a physical
instruction in a file from the methods that can reach it. For example,
multiple pool methods call the same private transfer helper.

| Host operation | ID | Instructions | Methods in the same file | Methods including checked imports |
| --- | ---: | ---: | ---: | ---: |
| Scoped transfer | `0x2c` | 34 | 85 | 86 |
| Mint | `0x22` | 4 | 4 | 4 |
| Burn | `0x23` | 3 | 3 | 3 |
| Register | `0x20` | 1 | 1 | 1 |
| External call | `0xa9` | 14 | 14 | — |

[Direct argument delivery](CODE_TARGETS.md#direct-asset-instructions)
covers all 42 principal sites. For every modeled terminal call it proves
the contiguous instruction sequence, ordered publication of input words
and final host registers. The [operand proof](CODE_ORIGINS.md) checks the
preceding selection steps and 109 static pairs of public methods and
specific write positions. Its assumptions identify the remaining
links to the source request and live state.

The 107 path witnesses count method and local operation pairs. Some
methods have more than one operation. There are 86 distinct public
methods with local principal writes and 87 with local or imported
principal writes. The [writer inventory](asset_roots.toml) gives their
names.

## From a file to a method

The driver passes the same in-memory file bytes used for comparison as
a byte length and a little-endian natural number. The length preserves
trailing zero bytes. File loading, conversion into Lean literals and the
source projection are trusted inputs.

1. [CodeHeader](SoraSwap/CodeHeader.lean) checks the baseline 49-byte
   header, ABI identifier, contract frame and literal table. It reads
   the ninth of 14 compact interface fields and checks the first and
   last fields of each 13-field entry row. The result contains unique
   method names and unique aligned entry PCs in bytes. It checks the
   literal descriptors, extents and padding that determine the code
   boundary. The [Python reader](../scripts/code_header.py) additionally
   checks the frame CRC and pointer hashes. The projection leaves
   unrelated metadata and payload contents opaque.
2. [CodeImage](SoraSwap/CodeImage.lean) splits the whole file at the
   supplied boundary. The header must end there, and the remaining bytes
   must form complete words. Every entry PC must lie in the code.
   `fetch_eq` relates instruction index *i* to the four raw bytes at
   the code offset plus four times *i*.
3. [CodeFlow](SoraSwap/CodeFlow.lean) decodes the instructions used in
   this build, including signed branch and jump offsets, 8-bit `SCALL`
   and 24-bit `SYSTEM`. It rejects unsupported opcodes, unrecognized
   host IDs, out-of-stream successors and indirect jumps other than the
   reviewed return form. These checks also apply to unreachable words.

## Two directions of the control-flow check

Python proposes five bits at each instruction, one for each row of the
table above. Lean checks that each instruction includes its own effect
and every successor's bits. Conditional branches have both successors.
A private call has edges to its target and its resumption point.
`CONTRACT_ABORT` terminates the current path. If it fell through,
the analysis could mistakenly include code in a neighboring function.
For other host calls, including the separate `ABORT` syscall,
the static graph conservatively includes the next instruction.

Lean proves that those bits cover every reachable host call. It also
requires a concrete path for **each** bit claimed at an entrypoint.
Inventing an operation or removing the only path to a required operation
fails the check. This proves exactness for the static graph. Branches
can have incompatible predicates, and a particular call may never
return.

[CodePolicy](SoraSwap/CodePolicy.lean) matches all method names and local
effects in both directions against the source plans. An import counts
as a dispatch at its parent. [CodeDispatch](SoraSwap/CodeDispatch.lean)
checks the substituted child plan against the named public callee
and follows any number of such hops. The [binding and argument
proof](CODE_TARGETS.md) recovers the selected child method from the
compiled setup at each of the 14 sites. The 22 caller and site pairs
cover precisely the named direct imports. These paths are checked
separately from the 107 method and operation pairs above.
[Image evidence](IMAGE_EVIDENCE.md) separately addresses which instances
those edges reference.

## Executions and private inputs

[CodeTrace](SoraSwap/CodeTrace.lean) starts with the name and PC decoded
from a file, a run with a return stack, and the host instruction fetched
at the resulting position. Private calls save their continuation and
returns consume that exact continuation. This first theorem takes
membership in the direct imports as a premise. The stronger
[CodeExecution](SoraSwap/CodeExecution.lean) theorem derives it from
a hop that follows the decoded artifact binding and ordinal. Execution
can stop early.

The generated `instructionTrace` theorem proves that every modeled
principal operation belongs to its public root's reviewed set. The root
is mutable and meets the role check. Supply changes and registration
require an approved issuer. The two special permission cases allow only
transfers. A read-only public method cannot reach a principal write
under these rules.

The [excluded IDs](SoraSwap/CodeDispatch.lean) include debug print and
log, private input and private numeric commitment, output commitment,
the test actor key and signing helpers, signatory changes and generic
instruction execution. Lean also excludes the unscoped and batch
transfer paths from these files. This constrains direct host instructions.
State, public arguments, events, contract calls and other allowed
interfaces can still convey information. See the [signer and data
proofs](PRIVACY.md) for the separate observer and key assumptions.

## Reproduction and limits

Run `make verify-lean-bytecode` from the repository root. The complete
comparison driver calls the instruction checker after checking report
coverage. It also checks reviewed portions of Iroha's baseline decoder,
metadata, host numbers, abort and call rules for changes. The ordinary
`make verify-lean` run builds the generic proofs and runs the
[header](../tests/test_code_header.py) and
[instruction](../tests/test_code_flow.py) tests on synthetic bytes.
The [joint tests](../tests/test_code_targets.py) also exercise call
frames, bindings, privacy rules and the physical inventory. The
[source tests](../tests/test_code_sources.py) cover altered operands,
paths, literal schemas, authority aliases and pool result slots.

The result does not establish live receiver addresses, all earlier
account and amount calculations, call multiplicity, actual path
feasibility, gas, host behavior,
rollback, compiler correctness or equivalence of the VM implementation
to the modeled steps. [Queue recovery](QUEUE_TRACE.md) and
[native payment replay](NATIVE_BRANCH_RECOVERY.md) have separate inputs
for order, amounts and execution. The check grants no live deployment,
confidentiality or settlement guarantee.
