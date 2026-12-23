# Sponsored execution fees

Iroha can charge a program’s vault when a signed intent selects the
program and an exact revision. **The modeled SoraSwap browser and
manifest publisher sign account-paid intents.** [SponsorAudit.account](SoraSwap/SponsorAudit.lean)
proves this for both signing paths. A matching observation cannot turn
either into a sponsored rejection, even for an enrolled user on a route
with a default sponsor.

The proofs below concern the separate Iroha path for an explicitly
sponsored transaction. All balances refer to the fee portion of the
transaction. A trade, pin storage transfer or unrelated payment requires
its own authorization and accounting.

## From a quote to a debit

[The worked example](SoraSwap/SponsorExamples.lean) uses one asset, a
custody account holding 14 tokens for a program, a one-token reserve and
a second account that receives gas fees. The signed maxima are 10 for
gas and 3 for Nexus. The actual fees are 6 and 3. When the burn is
denied, the transaction discards the provisional gas transfer, vault
change and counter updates together.

| Outcome | Program vault | Custody | Recipient | Supply | User epoch spent |
| --- | ---: | ---: | ---: | ---: | ---: |
| Opening snapshot | 14 | 14 | 0 | 14 | 2 |
| Successful payment | 5 | 5 | 6 | 11 | 11 |
| Paid rejection | 5 | 5 | 6 | 11 | 11 |
| Burn refused | 14 | 14 | 0 | 14 | 2 |

[The self-transfer example](SoraSwap/SponsorCases.lean) sets the gas
recipient to custody. The vault falls to 5 and custody retains 11.
The difference is the 6 received as gas. A program vault represents
a claim on custody. Adding the vault amount to the physical balance
would count those funds twice.

## Authorization

[Program selection](SoraSwap/SponsorPolicy.lean) checks the exact
sponsor pair, public fee scope, active revision, enrollment or eligible
exact route default, and every operation. A scheduled revision may
take effect only when due and safe. Older matching leases block it
through their inclusive expiry. A malformed allocation or a relevant
lease that cannot drain prevents resolution during this check.

A contract selector matches the address and expected code hash. An empty
entrypoint list permits all entrypoints for that pair. A native selector
checks its wire ID and any asset restriction. Every operation requires
an allow and no matching deny. An unresolved typed selector cannot
supply authorization. The model uses observed classification and typed
selector outcomes and assumes canonical sorted multisig lists. It checks
acceptance, leaving the detailed refusal classification to the host.

## What each limit means

[Admission](SoraSwap/SponsorAdmission.lean) groups quoted components by
asset definition. For each nonzero group the asset must be global,
the amount must fit the transaction budget, and the vault must cover
the amount plus its reserve. All three counters must have room. The
[capacity proof](SoraSwap/SponsorCapacity.lean) checks representable
quantities and uses these keys.

| Counter | Key within a program and asset |
| --- | --- |
| Block | Height |
| Program epoch | Floor of the saturating predecessor height divided by the positive epoch length |
| Beneficiary epoch | The same epoch and the submitting authority |

The revision selects budget terms. It is absent from counter keys.
Changing revisions therefore does not in itself reset a counter.

At [settlement](SoraSwap/SponsorFlows.lean), each positive component
is checked separately against its signed limit and the current budget.
The gas transfer goes first. The following Nexus burn sees the reduced
vault and updated counters. The transaction limit has no running
counter. In a synthetic example, a limit of 8 accepts 6 and 3
individually. Admission rejects their combined amount of 9.

[Quote coverage](SoraSwap/SponsorQuote.lean) closes this gap for a
reconciled quote. It derives component coverage from the same assets,
rates and signed component selection when the quote bounds bytes,
instruction count and both gas readings. [The history proof](SoraSwap/SponsorHistory.lean)
then bounds the combined debit by the admitted transaction budget.
An observation must establish that admission used those terms and
that the metering bounds hold. A pair of successful singleton checks
alone cannot establish that conclusion.

## Settlement and privacy

* [Payment](SoraSwap/SponsorPayment.lean) pairs each verified program
  debit with a transfer or burn from the configured custody slot. Other
  slots can only receive funds within this projection.
* [Backing](SoraSwap/SponsorPool.lean) preserves funding for a distinct
  list of vaults that includes the billed program and for independent
  reserves. The opening physical balance must cover both. To apply the
  result to every vault, the supplied list must include every liability.
* [Native replay](NativeSponsor.lean) reconciles the corresponding Iroha
  ledger events, stored cells, supply, accounts and window totals. The
  history theorem requires consecutive snapshots, a fixed layout and
  successful replay. A scale-safe starting ledger with checked steps
  and ready destinations suffices to construct an individual replay.
* [Successful settlement](SoraSwap/SponsorSettlement.lean) and
  [rejection settlement](SoraSwap/SponsorRejection.lean) use the same
  custody operations. A funded rejection needs a fitting terminal row,
  execution witness and prepared overlay. A failed fee attempt leaves
  the original fee snapshot intact. Deferral yields no final decision.
* [Receipts](SoraSwap/SponsorReceipt.lean) record positive Nexus burns
  against the program and revision, with no direct account payer or
  lease. The stronger [evidence check](SoraSwap/SponsorAudit.lean) ties
  the receipt and restored controller to the supplied external input.
  Gas alone can move assets without a Nexus receipt.
* [Budget privacy](SoraSwap/SponsorPrivacy.lean) and
  [output equality](SoraSwap/SponsorDisclosure.lean) allow unrelated
  programs, assets and individual user counters to change. When the
  relevant vaults and windows agree, these changes preserve admission,
  the projected physical effects and the observable rejection report.
  The proof fixes the ledger, input, policy and authorization outcomes,
  fee calculations and diagnostics. Shared counters can affect the
  verdict. Full reasons, fee metadata, public keys and other logs may
  disclose information.

The [vault proofs](SPONSOR_VAULTS.md) also account for funding,
locked capacity and withdrawals in the same custody layout. They
state the surplus required if a deposit uses the custody slot.
The [queue proofs](FEE_QUEUE.md) also account for competing pending
transactions and the release of their holds after posting.

## Reproducing the checks

The [offline commands](../README.md#commands) build the Lean examples
and run the [source guard](../scripts/check_sponsor_fees.py) and
[comparison](../scripts/check_sponsor_vectors.py). The optional
[Rust harness](../scripts/sponsor_vectors.rs) runs guarded Iroha
capacity and debit code against synthetic maps with real quantities.
[Lean](SponsorVectors.lean), Python and Rust agree on 361 inputs.
Both checks accept 152, both refuse 201, and 8 distinguish aggregate
admission from the raw settlement checks. These last cases bypass
admission in the harness to isolate the two checks.

The comparison assumes a resolved program and a global asset. It does
not submit a transaction or exercise a node. Verified Rust refinement,
concurrent scheduling, policy staging, relay execution, custody migration,
actual signature verification on a sponsored client,
authenticated storage and platform secrecy remain separate obligations.
Source guards also monitor some of those paths for changes. Their
hashes alone cannot prove behavior.
