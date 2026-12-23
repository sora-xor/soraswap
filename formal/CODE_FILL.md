# DLMM fill posting and payment

[CodeFillJournal.settled](SoraSwap/CodeFillJournal.lean) links the
compiled pool's posting loop to an approved direct or routed swap. For
a successful payment in the [audited history](CODE_POOL.md), it recovers
the ordered ledger operations, actual spend and payout. Committing
the draft reproduces the ledger, cursor and bin inventory of that
history. If authorization rejects the operations, the opening state
is preserved, including when the debit alone would succeed.

[CodeFillEvidence.each](SoraSwap/CodeFillEvidence.lean) starts with
the checked pool, router and bin bundles, an audited swap journal,
matching asset scales and pool address resolution. Pick any nonempty
successful invocation in that journal. The theorem builds its receipt
for every replay context with valid allocations, recovers the same
operations from the trade fields and gives the exact release condition.
The replay uses the approved caller, vault and asset identities.

The C10 proof [CodeC10PoolSwap.postedRows](SoraSwap/CodeC10PoolSwap.lean)
starts directly from the certified pool file. It follows the handle
returned by the planner into the posting loop. The journal results
above separately require an audited history and their own accepted
bundle. The C10 certificate alone supplies neither.

## What the image check requires

The generated C10 `poolImage` certificate requires
[CodeFillImage.check](SoraSwap/CodeFillImage.lean) for every pool file.
The direction interpreter checks the [live frame](SoraSwap/CodeFillBlocks.lean)
and compares all 85 words starting at PC 6796. Another 313 words
cover the fee helper and its three getters. All indices below count
executable words and include both endpoints.

| PCs | Checked action |
| --- | --- |
| 6796–6807 | Read the active bin and list length, initialize the index and cursor |
| 6808–6823 | Test the index and load the key, base reserve, quote reserve and fee |
| 6824–6866 | Stage both reserve stores and call the fee helper with the key, fee and input direction |
| 6867–6871 | Increment the index, save the key as cursor and return to the test |
| 6872–6880 | Publish the cursor before resuming payment |
| 2304–2437 | Handle zero fees, select the fee side and calculate fee pot and growth |
| 1644–1698, 3052–3113, 3114–3175 | Read share supply and either fee record |

The check also covers helper signatures, active bin and reserve paths,
integer keys, share supply, both fee map names, the two-field KSV1
schema and the selected numeric and offset literals. The pool,
the arithmetic checks and these blocks use the same file.

[CodeFillContinuation.boundary](SoraSwap/CodeFillContinuation.lean)
recovers a state at the loop gate from the accepted direction program.
Register 6 holds the third result of the call at 6790. Stack offsets
40, 48 and 56 hold direction, used input and payout. After the loop,
the resumed program at 6881 selects the same two payment calls for all
[permitted scratch writes](SoraSwap/CodePoolIsolation.lean).
[CodeFillSpills.resumed](SoraSwap/CodeFillSpills.lean) retains one
terminal fee state per posted row. It proves this property for their
combined caller-frame changes, with arbitrary encodings of the values.

## Success and refusal

[CodeFillPlan](SoraSwap/CodeFillPlan.lean) publishes the plan's rows
at the returned handle and sets register 6 to that address.
[CodeFillResume](SoraSwap/CodeFillResume.lean) runs the posting action
before either payment. The [loop](SoraSwap/CodeFillRun.lean) alternates
[loads](SoraSwap/CodeFillRead.lean) and [updates](SoraSwap/CodeFillPost.lean).
Each row sees the previous row's inventory, even for repeated keys.

- For a represented list, [acceptance](SoraSwap/CodeFillResult.lean)
  is equivalent to positive input-side share supply at every row with
  a nonzero fee. A zero fee needs no shares. The final cursor is the
  last key, or the original active bin for an empty list. The resulting
  inventory equals ordered replay of the reserves and fee credits.
- The [single-row proof](SoraSwap/CodeFillCredit.lean) also handles
  absent storage. A missing share record rejects a nonzero fee.
  A missing pot supplies zero pot and growth. It agrees with the
  total inventory model when the corresponding old values are zero.
- [CodeFillAttempt.erased](SoraSwap/CodeFillAttempt.lean) shows that
  discarding the read trace gives the uninstrumented result for any
  memory. On a represented list, [CodeFillStop.stopped](SoraSwap/CodeFillStop.lean)
  identifies the first unfunded fee and includes its four reads. No
  later payload is read. [CodeFillCommit.uncharged](SoraSwap/CodeFillCommit.lean)
  proves rollback even for a plan that passed the price checks.
- Linked starting books and a successful plan imply funding. Under
  that condition, `CodeFillPlan.complete` agrees with the source
  execution on success and rejection. The journal proof derives
  the link from the opening inventory and the approved snapshot.

## Data and keys

A list occupies 2,064 bytes, including two header words. The reader
loads the count separately. Each visited payload row contributes four
distinct aligned eight-byte reads, starting at offset 16. The
[bounds proof](SoraSwap/CodeFillBounds.lean) excludes header words
and unused rows from that payload trace. At capacity the final read
ends exactly at the allocation boundary. The same bounds hold for
the prefix read on a refused credit.

[CodeFillIsolation.hidden](SoraSwap/CodeFillIsolation.lean) holds the
venue, caller, request, inventory, ledger and admission rule fixed.
Varying a secret may change the checked image, matching host snapshot,
old heap, scratch registers and valid allocation. The proposal and
committed state agree, including on rejection. The `isolated` theorem
also allows changes to inventory when fee-bearing rows agree on
whether their input-side shares are positive. The transfers and final
ledger agree, as do the views at bins with unchanged starting books.

[CodeFillVisibility](SoraSwap/CodeFillVisibility.lean) renders the
posted rows and movements. The optional diagnostic appends decimal
payload offsets relative to the list base. Absolute addresses can
change with placement. Row counts, amounts, identifiers, fees and
relative offsets are public in this observation. A refusal trace can
also reveal the index of the first unfunded row.

[CodeFillProtection.protectedOutput](SoraSwap/CodeFillProtection.lean)
requires a passing scan over the whole successful rendering, including
the diagnostics and any surrounding bytes. This covers sensitive text
split across fields. With complete credential coverage and the stated
stable read, export and clock conditions, the raw and escape-decoded
views exclude the modeled private text, key export and signer DER bytes.
See the [privacy assumptions](PRIVACY.md). This theorem does not cover
unscanned logs, error messages, timing, memory erasure or key custody.

## Batches from different signing profiles

[CodeFillPublic](SoraSwap/CodeFillPublic.lean) reconstructs a successful
receipt from the venue snapshot, trader, amount offered, whether a
router was used, display names and scope. It derives the spend from
reserve deposits plus fees and the payout from reserve withdrawals.
This requires successful signed payments on both sides of a comparison.
Changing the minimum or signing profile can still change admission.

[CodeFillBatch.release](SoraSwap/CodeFillBatch.lean) is a Lean model
for releasing multiple receipts. Each payment may have its own
history, signing population, credential selection and private texts.
An empty batch fails. Each payment's check runs on the **entire**
concatenation, including any supplied prefix and suffix. For example,
two individually clean synthetic receipts end and begin with the
digits and sign that form `6472-7199` at their join. Declaring that
text private blocks the combined output.

[CodeFillRelease.agreed](SoraSwap/CodeFillRelease.lean) proves that
two batches with the same ordered trade fields and surrounding bytes
produce identical bytes if both releases pass. These bytes satisfy
the protections for participants in both batches. The decision to
release can differ because it depends on the private scans. The model
makes no claim that a live client runs this check before sending data.

## Trust boundary and reproduction

The checked interpreters exchange typed values and symbolic register
labels. They assume the host's codecs, arithmetic, storage, ABI,
admission and atomicity, plus stable typed envelopes in a disjoint,
aligned allocation. The [planner proof](CODE_PLAN.md) derives the same
physical rows with a forward interpreter and compares them with
[modeled traversal](CODE_BIN.md). Its separate projections still
assume typed live values at their boundaries.
These proofs do not supply a whole-VM execution, prove cryptographic
security or authenticate a deployed image or a live user.

Run `make verify-lean` for the library, audit and regression tests.
Use `make verify-lean-c10` for fresh C10 artifacts. The focused
tests cover [image changes](../tests/test_code_fill_image.py),
[execution and rollback](../tests/test_code_fill_loop.py) and
[disclosure](../tests/test_code_fill_privacy.py) with synthetic inputs.
