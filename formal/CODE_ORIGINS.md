<!-- SPDX-License-Identifier: Apache-2.0 -->
# Which values reach each asset instruction?

The current local build has **42 direct writes in 28 functions**. Lean
checks where their operands enter the final instruction sequences and
how they reach the host. The proof covers all 34 scoped transfers, four
mints, three burns and the sale registration. It leaves explicit conditions
on earlier computations and host behavior.

## Reproduce the checks

Run `make verify-lean-bytecode` from the repository root for the local
artifacts. The [instruction checker](../scripts/check_code_flow.py)
calls the [source checker](../scripts/check_code_sources.py) on the same
snapshot and compiled byte strings as the [call proofs](CODE_TARGETS.md).
The ordinary `make verify-lean` target builds the general theorems, audits
dependencies and runs synthetic tests. Neither procedure needs a user key.

The source checker regenerates the [argument table](SoraSwap/AssetBindings.lean)
in memory and requires byte equality. It checks the immutable authority
bindings and both tokenized router branches, including use of the pool
result. These checks trust the Kotodama source reader. The reviewed
[site catalog](SoraSwap/CodeCatalog.lean) proposes the source function,
zero-based write ordinal, instruction position and operand locations.
Those positions are word offsets within the code section.

## From a public entrypoint to one write

The generated `selectedWrites` theorem instantiates
[CodeOrigins.Result](SoraSwap/CodeOrigins.lean). Each projected write
has a corresponding physical site. Every physical principal instruction
has a matching catalog record, even without a public predecessor.
Both the function and ordinal pair and the file owner and word position
pair are unique. Lean compares the operation, named arguments and
expression strings with the source table in order. The proposed mapping
is reviewed input. For example, identical expressions at two sites do
not identify which source statement the compiler translated.

[CodeEntry](SoraSwap/CodeEntry.lean) checks both directions of the
correspondence between static reachability and the [within-contract
call graph](SoraSwap/CodeLocal.lean). Every public root that can reach
a writer has a checked path to **each** of its writes. A backward
closure excludes unlisted paths. The 109 positive pairs count roots
and individual write positions. [CodeSteps](SoraSwap/CodeSteps.lean) checks all 109
positive witnesses using a private return stack. They traverse 66,201
steps in this build, counting shared paths repeatedly. A call must enter
its callee and each return must consume the saved continuation. A write
can occur while a call is pending. The proof allows either conditional
branch and assumes no particular guard values. Whenever
a modeled execution reaches a write, the history contains both contiguous windows below.
The [import proof](CODE_TARGETS.md) handles calls between files.

1. [Selection](SoraSwap/CodeSelection.lean) interprets up to 18 instructions
   per site, 449 in total. It permits copies, loads, pointer literals,
   named state reads, decoding and the two context reads. The proof
   commutes with arbitrary interpretations of registers and successful
   read operations. [CodeOrigin](SoraSwap/CodeOrigin.lean) checks the
   typed state key and KSV1 schema, including pointer lengths, checksums
   and marked digests. All transfer scopes select the zero register value.
2. [Publication](SoraSwap/CodePublish.lean) covers another 586 instructions.
   [CodeDelivery](SoraSwap/CodeDelivery.lean) proves the exact ordered
   publication log. With the specified input meanings and value-preserving
   publication, the final host registers have the source values in ABI
   order. The registration adds three constants for `SALE`, fractional
   scale 28 and one mint. Their host interpretation is a premise.

## What supplies the operands?

[CodeInputs](SoraSwap/CodeInputs.lean) counts **159 variable argument
occurrences**, plus the three registration constants. Of the 159, 101
come from registers, 13 from frame slots, three from register-based
loads and one from an indirect frame load. The remaining 41 are state
or context reads.

| Origin | Occurrences | What still has to hold |
| --- | ---: | --- |
| Named account or asset state | 31 | The typed reads return the intended live scalar |
| Authority or contract subject read directly | 10 | The host supplies the correct identity |
| Verbatim private helper parameters | 56 | The caller supplies the right words in the table at capture |
| Authority stored as `user` or `trader` | 12 | The host supplies the authority and the specified N3x frame reads are isolated |
| Other expressions | 50 | Apply the class-specific proof and its host assumptions below |

[CodeInventory.partition](SoraSwap/CodeInventory.lean) checks the five
disjoint classes below. The generated `classifiedWrites` theorem supplies
the corresponding proof for each source write and for each physical
instruction. All 162 source arguments are included. The third column
counts uses in the last row of the preceding table. A field used twice
counts twice.

| Proof | Writes | Other expressions |
| --- | ---: | ---: |
| Verbatim transfer helpers | 13 | 0 |
| Margin and perpetuals | 2 | 2 |
| Router debit and credit, both directions | 4 | 4 |
| Sale registration and issuance | 2 | 4 |
| Bridge, N3x, RWA and vaults | 21 | 40 |

This inventory is complete for direct principal instructions in the
checked local files. The proofs have different hypotheses. In particular
a result slot can hold a value whose arithmetic has yet to be verified
against the compiled implementation.

## The private transfer helpers

[CodeCarry](SoraSwap/CodeCarry.lean) checks the incoming edges, raw
argument loads and allowed destinations of intervening writes for 15
private transfer helpers. [CodeHelper](SoraSwap/CodeHelper.lean)
matches retained registers to the declared parameter positions.

For 13 helpers, [CodeHelperScope](SoraSwap/CodeHelperScope.lean)
reconstructs the entire transfer from the captured words, the scope
and, for cover and options, the named settlement asset. Two modeled
payments have the same interpreted host arguments if and only if these
reconstructed fields agree under the supplied interpretations. The
proof allows different pointer representations, different paths to the
instruction and changes to the argument table after capture.

For the last two helpers the generated `computedHelpers` theorem
checks the literal words and the edges of the success branches.
[CodeComputed.published](SoraSwap/CodeComputed.lean) starts with an
actual modeled history reaching the computation, recovers all four
table words, and follows the specified branch through publication.

| Helper | Computation starts | Steps | Guard for this path | Computed field |
| --- | ---: | ---: | --- | --- |
| Margin | 2131 | 27 | Present collateral record | Asset decoded from `MarketCollateralAsset` at the captured market key |
| Perpetuals | 9173 | 24 | Conversion status zero | Converted quantity for the captured amount |

[CodeHelperPrivacy](SoraSwap/CodeHelperPrivacy.lean) predicts whether
these tests admit the path and, on success, the interpreted transfer.
For fixed host functions and interpretation, changing unrelated memory
and registers cannot affect that observation. The proof fixes the four
words at capture and the decoded collateral word only for an existing
margin record. The market key saved at frame offset 72 must be separate
from that field. A [regression test](../tests/test_code_computed.py)
shows the difference if the two coincide. The memory model uses word
reads at natural-number byte addresses. Pointer validity, allocation,
conversion semantics, address bounds and the calling context remain
assumptions for this computation. The [complete helper proof](CODE_MOVE.md)
separately executes every guard and error path from helper entry under
a typed host model. It identifies the exact payment or absence of a
payment and connects the result to the ledger and the receipt.

## Launchpad executor

The [executor proof](CODE_SEED.md) matches the two helper calls to the
factory, executor, configured pair and positive quantities. A direct
signer fixes both deposits. A factory activation specifies a sale
whose plan supplies the pair.

## Cover payments

The [cover proof](CODE_COVER.md) checks five public routes through
the payment helper at word 2002. The reserve receives premiums and
funding. The owner can withdraw only surplus. The policy record fixes
the beneficiary even when another caller pushes a delayed payment.

## Farm payments

The [farm proof](CODE_FARM.md) checks the four calls into the move
helper at word 1602. Authorized deposits and reward funding debit the
caller. Withdrawals and claims debit the configured treasury. The
claim amount depends on the checkpoint and the reward asset scale.

## Margin payments

The [portfolio margin proof](CODE_MARGIN.md) follows deposits from
the account owner to the registered vault. Withdrawals pay the owner.
A positive seizure pays the market controller. A zero seizure still
updates the account and produces no ledger row.

## Operator payments

The [operator registry proof](CODE_OPERATOR.md) checks all four routes
through word 1363. The caller funds a bond or fee accrual. The stored
owner collects the full pending bond or fees from the appropriate
vault. The checks distinguish staged writes from ledger commits,
including a rejected self-withdrawal.

## Referral payments

The [referral registry proof](CODE_REFERRAL.md) follows both transfer
directions through word 1703. An accrual takes its amount from the
signed call. A claim pays the authenticated owner the pre-call pending
amount. The asset and treasury come from the immutable configuration.
The ordered replay retains the original ledger admission function at
each posted call.

## Intent router calls

The [intent proof](CODE_INTENT.md) follows every payment to word 1768.
Opening uses the authenticated maker, asset and signed input.
Cancellation uses the retained input and maker. A fill can send
output from the solver to the maker, then input from custody to the
solver and the treasury. Lean recovers the ordered packets from the
retained row and ties the journal position to the signed call.

## Conditional escrow calls

The [escrow proof](CODE_ESCROW.md) checks the shared transfer at word
1290. Funding takes the authenticated maker and supplied asset and
amount. Settlement reads the asset and amount from the selected ID.
The stored taker receives an acceptance. The stored maker receives
a cancellation or refund. A trigger uses its event ID and condition,
which are absent from the signed method arguments.

## Local bridge calls

The [bridge proof](CODE_BRIDGE.md) resolves the sender from the
authenticated caller, the local asset and vault from route bindings,
and the inbound recipient from the request. It checks each reached
comparison, including proof authority, reserve and duplicate checks.
The transfer at word 3263 can charge a fee, lock or release. The
foreign paths burn at 2694 and mint at 2013.

## RwaMarket calls

The [market execution proof](CODE_RWA.md) resolves the four payment
packets against the caller, custody account and recorded terms.
It checks missing records and the first failed guard before decoding
the writes and return value. Host replies distinguish the selected
path from every other modeled path of the same method.

## VaultManager calls

The [vault execution proof](CODE_VAULT.md) follows the deposit,
request and claim methods from public entry to return or abort.
The claim reads the vault ID and payout quantity from the named
request. The proof checks the ordered publications, payment packets,
state keys, new values and saved directory position.

## N3x authority across private calls

The generated `userAliases` theorem uses [CodeAlias](SoraSwap/CodeAlias.lean)
and [CodeUser](SoraSwap/CodeUser.lean) to locate the authority read and
copy. The router needs no private return premise. For N3x the generated
`privateReturns` theorem checks the following cases in the same image.

| Call PC | Target | Register | Store PC | Reload PC | Slot in the callee frame |
| ---: | ---: | --- | ---: | ---: | --- |
| 211 | 63 | r23 | 66 | 96 | 24 |
| 222 | 2821 | r23 | 2833 | 3068 | 88 |
| 840 | 63 | r8 | — | — | Kept in the register |
| 852 | 2038 | r8 | 2050 | 2474 | 136 via r27 |

[CodeSpill](SoraSwap/CodeSpill.lean) checks local edges, store and
reload operands, and write destinations. For the extended displacement
it rules out jumps into the middle of either address setup.
[CodeFrames](SoraSwap/CodeFrames.lean) tracks a separate cell for each
activation. A nested call can suspend a tracked caller only while its
word is saved. Every returning path must already have the saved value
in the register before RET. [CodeReturns.site](SoraSwap/CodeReturns.lean)
uses this result in the argument delivery proof.

The memory assumption is that the designated load reads its own
activation's isolated cell. This includes correct frame addressing,
preservation of the caller frame, and absence of aliasing writes from
other pointers, callees or host operations. [CodeCells](SoraSwap/CodeCells.lean)
constructs a compatible interpretation for every finite history and
initial machine. It preserves the supplied authority and initial
registers. It changes only results of loads into the tracked register.
A proof of isolation for concrete VM addresses remains open.

## The router on both swap directions

The generated `routerSwaps` theorem checks [CodeSwap](SoraSwap/CodeSwap.lean)
against the actual calls and the transfer sites.

| Input | Debit PC | Pool call and PC | Credit PC | Output |
| --- | ---: | --- | ---: | --- |
| Base | 1577 | `swap_exact_in_base` at 1597 | 1634 | Quote |
| Quote | 1684 | `swap_exact_in_quote` at 1704 | 1741 | Base |

[CodeExchange.exchange](SoraSwap/CodeExchange.lean) proves that each
credit has the corresponding earlier debit and call in its history.
The debit charges the captured trader. Its quantity and the minimum
word survive into the two pool argument slots. The three instructions
after the call load the single result from the same return address,
frame plus 128 bytes. When replay agrees with that load, the credit
pays the returned value to the same trader in the opposite asset.
The theorem uses a common interpretation of router state, successful
loads, the modeled register effects and value-preserving publication.
It allows any pool result. The [router proof](CODE_ROUTER.md)
adds the signed request, full-fill quote agreement, rollback, settlement
and public history readback. Its price guarantees assume a child that
implements the directed pool model.

## Sale registration and issuance

[CodeSale](SoraSwap/CodeSale.lean) checks the entry for
`create_token_sale` at word 4442, the registration at 4562 and mint
at 4581. [CodeSaleWords](SoraSwap/CodeSaleWords.lean) tracks the domain,
asset and initial supply from table offsets 8, 16 and 40. The registers
at selection are r23, r9 and r6 respectively. The [control proof](SoraSwap/CodeSaleFlow.lean)
checks both calls at words 4487 and 4531, their returns, five saves and
reloads and the incoming edges for all modeled histories. The two result
stores through r29 must be disjoint from the private save slots.

[CodeSaleIssue](SoraSwap/CodeSaleIssue.lean) proves that reaching issuance
requires the preceding registration and that the two frames carry the
same asset. Registration alone does not imply a subsequent mint. With
the posted sale's initial conditions and links to the ticket, factory
account and registration constants, [CodeSaleReceipt](SoraSwap/CodeSaleReceipt.lean)
also gives the final supply, factory and treasury balances and closed
issuance policy.

## Earlier inputs for 21 writes

[CodeRecipes](SoraSwap/CodeRecipes.lean) specifies 11 public methods and
two private lookups. [CodeResolved](SoraSwap/CodeResolved.lean) checks
the ABI, local source binding and ordered argument types for each
selection. The 40 expressions break down as follows.

| Contract | Writes | Uses | What the proof identifies |
| --- | ---: | ---: | --- |
| Bridge | 2 | 6 | Recipient or sender, route asset and amount |
| N3x | 11 | 14 | Deposits, burned units, quote outputs, fee reserves and recipient |
| RWA | 4 | 10 | Redemption owner, share and NAV assets, shares and payout |
| Vaults | 4 | 10 | Vault key, custody, underlying and share assets, amounts and shares |

The [certificate generator](../scripts/check_code_values.py) proposes
a sparse table of known words. Lean checks the following claims against
the same image bytes used by the instruction proof.

* [CodeFacts](SoraSwap/CodeFacts.lean) models registers, stack, argument
  and result areas and allocated boxes. A missing entry permits any word.
  [CodeValues](SoraSwap/CodeValues.lean) proves that the proposed facts
  hold on every modeled path from the entry after frame allocation.
  Unknown branch tests require both successors. A private call summarizes
  a successful return and records its destination, inputs, result size
  and selected slot.
* [CodeRanks](SoraSwap/CodeRanks.lean) checks decreasing ranks and one
  possible return PC per activation. It treats a private call as a step
  to its continuation. This justifies fresh box identities per allocation
  PC in this model. It does not prove termination of the callees.
* [CodeTrack](SoraSwap/CodeTrack.lean) checks the prologue, marked read
  PCs, required operands and private results. The 20 success profiles
  include all combinations of optional reads. Another 13 profiles each
  mark a mandatory read absent, leaving other outcomes unconstrained.
  A missing required record excludes the affected selections.
  [CodeWalk](SoraSwap/CodeWalk.lean) supplies independently checked paths
  to every selection and helper result for every success profile. Other
  guard conditions may rule out these paths in the VM.
* [CodeData](SoraSwap/CodeData.lean) checks 17 named fields against the
  state layout, literal contents, checksums, key types and value schemas.
  It also checks the two typed zero defaults. A read means the value
  **at that read**, including before the fee reserves are cleared.
* [CodeLookups](SoraSwap/CodeLookups.lean) traces each selected helper
  result back to an earlier call with the correct input table. At word
  4087 the bridge uses `RouteLocalAsset[route]` or `ListingFeeAsset`.
  At 681 the RWA helper returns `RedemptionMarket[redemption_id]` or
  the ID itself, which then indexes `MarketNavAsset`. Each alternative
  has a checked return path. The caller and helper are separate symbolic
  activations joined through the ABI. They still require the VM to pass
  the argument, result and storage context faithfully.

[CodeVisible](SoraSwap/CodeVisible.lean) derives the ordered host frame
from the typed dependencies. For one fixed selection and recipe, two
successful observations coincide exactly when the interpreted dependencies
agree. The interpretation covers the known memory words, storage reads,
context identities and scope. Publication must preserve those views.
The machine model assumes isolated memory regions, the stated register
and host effects, stable marked read outcomes during one activation and
successful private returns. The N3x result at target 2038 uses slot 0 of
four words. The redemptions at 2821 use slots 0 through 2 of six. These
proofs check the inputs and selection of those slots. The
[N3x arithmetic and settlement proofs](CODE_BASKET.md) derive the full
tables from the compiled quote programs and compare each caller's
ordered ledger batch and storage writes with the hub model.

[CodeValueReceipt](SoraSwap/CodeValueReceipt.lean) handles local signed
bindings. Direct parameter text and authority come from the ticket.
Other inputs must agree with the restricted journal reader. These include
the authority fallback when cancelling a redemption without a stored
owner. The reader can use the predicted operation amount when the source
readers do not supply it. The result preserves the modeled signer
protection and gives a matching value for every ledger field.

## Signed operations and receipts

[CodeApproval.locate](SoraSwap/CodeApproval.lean) starts with an issued
approval, a checked source path and an operation position. It follows
the complete call chain to the terminal writer, preserving the ordinal,
expression list and operation kind. The approved position determines
a unique catalog record. Repeated positions may use the same record.

[CodeReadback](SoraSwap/CodeReadback.lean) reads the account and asset
operands and the quantity from the ticket and operation-indexed inputs.
It distinguishes an amount requiring a separate calculation from an
applicable reader that failed. For aligned operations, an absent quantity
requires all four selectors to be absent. They cover a signed field,
a map read, a formula and a local calculation.

[CodeJournal.locate](SoraSwap/CodeJournal.lean) applies to each occurrence
in a modeled committed journal that passes the existing signer, source,
price and hook reviews. The result includes the [receipt](SoraSwap/WriterReceipt.lean),
its authorization and ledger equations, and the compiled record. The
independent [batch prediction](SoraSwap/SourceBatch.lean) supplies an
amount only when the four selectors are absent. This includes amounts
requiring the complete swap, N3x or hook plan.

[CodeScoped.receipt](SoraSwap/CodeScoped.lean) preserves the observed
signer tag, the receipt's key protection predicate and all modeled
ledger fields when the reviewer uses the [projection](SoraSwap/SourceScope.lean)
for that request. The projection limits directory entries, indexed reads
and pricing inputs. It still needs shared configuration and the
specified request. The delivery theorem requires that machine values
agree with those readings and that publication preserves the interpreted
values. It covers the ledger fields. Registration metadata and scope
are checked separately by the publication proof.

[CodeSigner.delivery](SoraSwap/CodeSigner.lean) ties a local signed
receipt to the authority in the physical frame. The inventory covers
12 alias sites and 20 static combinations with local entrypoints. For
a matching reviewed operation the signed authority resolves to the
ledger account at the same slot where the host sees the machine
authority. The restricted reader still recovers that account. The host
must actually supply the signed identity and interpret its word correctly.

The eight static combinations through `settle_twamm_slice` use a
cross-contract router call. Lean checks that these bindings do not
classify the router authority as the outer signer. The counts include
both branches of a router call even when only one direction can execute.
They do not assert guard feasibility or identify the caller on a live VM.

The generated `compiledDeposit` theorem specializes the
[synthetic signed deposit](SoraSwap/CodeJournalExamples.lean) to the
current path table, given the compiled correspondence theorem. This
models one completed DLMM quote transfer. The receipt identifies the
expected site under the reviewed projection. It cannot attest which
instructions ran on a live chain or establish real signer key secrecy.

## Disclosure boundary

[CodeExposure](SoraSwap/CodeExposure.lean) and
[CodeEvents](SoraSwap/CodeEvents.lean) compare interpreted arguments
across sites and ordered sequences, allowing different pointer encodings.
For valid occurrences, fixed registration constants and value-preserving
publication, two sequences have identical host observations **if and
only if** they have the same ordered operations and interpreted selected
inputs, including scopes. A change in count or a change to a selected
amount is observable. Unrelated registers may vary.

For [user data and keys](PRIVACY.md), this reduces independence of this
observation to independence of that sequence from private inputs. Each
occurrence must have a checked execution history. Joint feasibility of
the histories, absence of secrets in selected inputs, control decisions,
other interfaces, timing, storage and live signer custody remain outside
this result. The local proof does not authenticate deployed code.

## What the committed arguments reveal

[CodePublicFrame](SoraSwap/CodePublicFrame.lean) recovers the ledger
operation from an interpreted frame and the public account and asset
dictionaries. It applies to all four operation kinds. It treats transfer
scope and the registration metadata and domain as additional observable
values. Canonical spelling of the accounts and assets is needed for
the converse. Different strings can resolve to the same identity.

For a complete recording of committed rows, [CodePublicLog](SoraSwap/CodePublicLog.lean)
recovers the ordered operations, including repetitions. Given an initial
ledger it reconstructs final balances, supplies and issuance policies.
Replay uses the history of successful operations, omits rolled-back
batches and checks the ledger's arithmetic and policy rules. It cannot
authorize a request. With canonical spelling, changing private inputs
leaves the observed sequence unchanged exactly when the operations and
additional observable values stay unchanged in order.

[CodeLogProtection](SoraSwap/CodeLogProtection.lean) relates each
interpreted event to a signed journal row and combines reconstruction,
ledger backing and a conditional offline scan. It requires evidence of
the one-to-one, ordered correspondence. A live trace can include failed
operations and other outputs. See [the privacy boundary](PRIVACY.md)
for the scan's exact input and its limitations.
