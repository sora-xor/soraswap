# Farm custody

[FarmCustody.lean](SoraSwap/FarmCustody.lean) connects the reward index and
stake totals in [FarmLedger](SoraSwap/FarmLedger.lean) to admitted principal
transfers in [Ledger](SoraSwap/Ledger.lean). The staking and reward tokens
may be the same asset. The treasury can start with an arbitrary surplus.
One user may own several positions and also fund rewards.

## Statements

* `projection` recovers a valid reward history from a custody history.
  Funding advances the index under the previous budget before adding the
  deposit. Stake changes checkpoint the original amount. Claiming
  transfers the accrued amount rounded down to a whole reward tick.
* `wallet` reconciles each non-treasury wallet in each asset. The closing
  balance plus current stake and cumulative reward funding equals the
  opening balance plus rewards received. Each term counts only when the
  asset matches. Stake withdrawals reduce current stake.
* `treasury` reconciles the treasury in every asset. The closing balance
  plus withdrawn stake and paid rewards equals the opening balance plus
  stake deposits and reward funding. Both equations hold for every history
  length without a rounding bound.
* `supply` preserves every issuance policy and total supply. If balances
  sum to supply initially, they do so after each history.
* `principal` proves exact coverage of all stake on top of the opening
  balance when the assets differ. If the assets coincide,
  `protectedStake` gives a lower bound for that same amount under the
  rounding condition below. `rewardReserve` also includes unspent budget
  and all accrued and earned unpaid rewards.

## Rounding and scope

One model unit is 10⁻²⁸ of a token. One reward tick is the smallest
transferable amount of the reward token in these units. The conservative
allowance from the reward accounting proof increases by at most one
billionth of a model unit per actual stake resize. Therefore
`protectedStake` requires fewer than one billion times the reward tick
in resizes. `rewardReserve` requires fewer than one billion resizes.
These bounds are sufficient. The following results also apply when
the number of resizes exceeds them.

### Other ways to establish reserve coverage

[FarmPrecision](SoraSwap/FarmPrecision.lean) proves that the treasury
covers its opening balances, all principal, the remaining reward budget,
and accrued and earned unpaid rewards. This includes the case in which a
single token serves both roles. Any of these conditions suffices.

* All stake requests use one position name. There is no bound on the
  number of resizes or emissions. Requests for other actions may name
  other positions.
* At the chosen endpoint, the sum of the signed rounding changes is less
  than 10⁹. A rejected attempt contributes nothing. At a checkpoint, the
  proof subtracts the old carry and discarded fractional entitlement from
  the new carry. The carry is the difference between rounding the shares
  together and rounding them separately. The change is positive exactly
  when the carry increases from zero to one with no discarded fraction.
* For a closing snapshot with P registered positions, including fully
  withdrawn ones, let E be the smaller of the current slot and the total
  funded amount minus the remaining budget, in model units. If
  `max(E − 1, 0) × max(P − 1, 0) < 10⁹`, the snapshot suffices.
  [FarmWindow](SoraSwap/FarmWindow.lean) bounds the number of positive
  emissions by E. The first emission has no inherited carry. Each later
  emission can cost at most P − 1 scaled units. The smaller of this
  allowance and the resize count also bounds distributed rewards. For
  stake coverage alone the threshold increases to 10⁹ times the reward
  tick.
* To certify every prefix, replace E in the product with the elapsed slots
  since initialization. [FarmClock](SoraSwap/FarmClock.lean) proves that
  translating accepted calls to an initial slot of zero preserves the
  financial state. Both the slot and the number of positions are
  nondecreasing. For instance, two positions over at most one billion
  elapsed slots satisfy this condition regardless of the request count.

The [rounding example](SoraSwap/FarmPrecisionExamples.lean) uses a
same-asset treasury, two owners and a fractional carry of one third.
A stake increase and withdrawal produce changes of +1 and −1. An
intervening wrong-owner withdrawal is rejected. The treasury ends with
17 units and covers the opening 5, stake of 5, remaining budget of 4
and one unpaid unit. The [height example](SoraSwap/FarmClockExamples.lean)
replays these calls starting at slot 10¹² and certifies every prefix
including a rejected rewind. [FarmOpening](SoraSwap/FarmOpening.lean)
supplies the corresponding opening conditions for posted payment audits.

### Exact coverage over a history

[FarmMonitor.audit](SoraSwap/FarmMonitor.lean) takes a venue, the opening
ledger, the initial height and the complete list of requests. It returns
the lowest signed treasury margin across all prefixes, including the
opening balance. No limit on positions, resizes or slot range is needed
to compute or verify the answer.

The margin is the treasury balance of the reward asset after subtracting
its opening balance, the unspent budget, all accrued and individually
earned rewards, and any stake in that asset. The monitor starts at zero.
A zero result proves coverage throughout. A negative result identifies
the size of the worst shortfall. The theorem `attained` proves there is
a prefix with exactly that margin. The checker does not return the
prefix index.

[FarmAccrual](SoraSwap/FarmAccrual.lean) proves that both subtractions
in each reachable position's pending reward are nonnegative. Thus a
positive emission increases the combined position values and aggregate
rounding gap by exactly the emission times 10⁹. At a checkpoint, the
signed change in [FarmPrecision](SoraSwap/FarmPrecision.lean) is also
exact, including a carry reset by a sole remaining staker.

[FarmMargin.treasury](SoraSwap/FarmMargin.lean) gives the resulting identity
for every prefix, with all terms expressed in scaled units.

```text
margin × 10⁹ + sum of signed changes
    = aggregate rounding gap + sum of (pending mod 10⁹)
```

The right side counts fractions still in the book. It can offset a
positive sum of changes. Comparing the two sides gives a necessary and
sufficient test for the reserve condition used by posted farm payments.

[FarmEmission](SoraSwap/FarmEmission.lean) proves that the margin after a
successful call is exactly the margin just after its slot advance, before
any top-up, resize, or payout. The monitor skips rejected calls, calls
without emissions, and calls whose accumulated changes already rule out
a new minimum. Otherwise it reads the position fractions at the advanced
index. It uses the pre-call stake and budget even for deposits. A
standalone sync can set the minimum without posting any payment.

In the [two-position example](SoraSwap/FarmMonitorExamples.lean) the margin
at slots 1, 3 and 4 is 1, 0 and 1. Omitting the middle sync gives a minimum
of 1 over that interval. A refused claim and a rewind leave the minimum
unchanged. The examples also certify every prefix of the earlier history
with a positive rounding change.

[FarmDebit and FarmAllowance](FARM_CALLS.md#wallet-losses-across-signing-keys)
separately reconcile the user's outgoing stake and funding with signed
browser requests.

These theorems prove the verdict for any supplied history. They do not
assert that every possible history passes or introduce an on-chain
reserve guard. The model still assumes the custody conditions below.

### Assumptions

The model decomposes successful calls into synchronization, registration,
checkpoint, transfer and payment steps. It permits intermediate histories
as well. To interpret a call, use the actual block height and preserve
the source order of steps. For example, stake changes follow a sync,
and a claim synchronizes and checkpoints before payment. The history
also permits payment of an existing accrual without that extra sync.
Each transfer must pass the supplied ledger policy with adequate
funds and distinct participants. The proof assumes atomic rollback of
rejected calls, a fixed configuration, correct selection of the owner's
position, aligned amounts, representable arithmetic and no outside ledger
activity including fees. Positions are indexed from the end of the list.
Registration adds a fresh slot at the front. Binding a name to a slot and
authenticating its caller remain host and source assumptions.

[The source check](../scripts/check_farm_ledger.py) reviews transfer
endpoints, guards and projected arithmetic in [farm.ko](../contracts/farms/farm.ko).
[The kernel example](../tests/test_farm_custody.py) starts with two surplus
units in the treasury. A separate donor funds four units and the staker
deposits eight. After the four-unit payout and a withdrawal of three, the
treasury holds seven, covering the two original units and the remaining
five of stake. The example also checks a refused payout and a repeated
claim without new accrual.

[The farm journal](FARM_JOURNAL.md) binds these movements to the four
public methods and recovers the ledger grant at each transfer.
[The call model](FARM_CALLS.md) derives these histories from named requests,
including both accepted and refused invocations.
