# The farm transfer journal

[FarmJournal](SoraSwap/FarmJournal.lean) connects [farm custody](FARM.md) to
[public call plans](SoraSwap/AssetAccess.lean) and the
[committed principal journal](SoraSwap/AssetHistory.lean). It records one
transfer per successful asset-moving step in [farm.ko](../contracts/farms/farm.ko).

| Public entry | Asset | From | To | Sum of transfers |
| --- | --- | --- | --- | --- |
| `farms.farm.fund_rewards` | Reward | Funder | Treasury | `funded` |
| `farms.farm.stake` | Principal | Staker | Treasury | `deposited` |
| `farms.farm.unstake` | Principal | Treasury | Staker | `returned` |
| `farms.farm.claim` | Reward | Treasury | Staker | `distributed` |

## What is proved

* `bind` uses bundle approval and the four names in the transfer inventory
  to find actual entries whose plans admit a transfer. Each requires the
  `AssetOps` role. The caller's ledger grant is a separate check.
* `Trace` uses the constructors of `FarmCustody.History` to compute each
  transition. It records the method, caller, amount and admission function
  in order. Synchronization, registration and accrual alone leave the list
  unchanged. `exists_trace` supplies a witness for every reachable custody
  state. Different histories can reach the same state, so `checked`
  quantifies over **every** matching trace.
* `accepted` proves that replay with the retained admission functions
  succeeds. `posted` gives the identical closing ledger and the exact list
  of entry and operation pairs, including repeated identical rows.
  `atPayment` takes any split of the list around one payment. It derives
  the grant at the state after that prefix, a positive amount, distinct
  endpoints, sufficient funds and the balance change for every account.
  Executing the suffix from the next state reaches the closing ledger.
* `counts` recovers the four counters by summing transfers under their
  public names. This works even when principal and reward are the same
  token. `reconcile` also derives the asset plan mapping, attribution of
  every committed row and the full balance, supply and issuance equations
  from `AssetHistory`. `checked` packages these facts for a public bundle.

## Scope

The projection inherits the [custody assumptions](FARM.md#rounding-and-scope).
Its successful steps can include intermediate checkpoints. Applying it to
contract calls requires the correct order of synchronization, registration,
accrual and transfer, the correct block heights and a faithful mapping from
position names to owned slots. In particular a claim must use the accrued
record at the point of payment. The [source check](../scripts/check_farm_ledger.py)
reviews the contract guards and transfer arguments. The bundle establishes
reachability of the transfer kind. The directions and amounts above come
from the custody transitions.

Only successful movements appear in the trace. `refused` separately shows
that a refused singleton transfer leaves the ledger and journal for any
following calls unchanged. Rolling back contract storage remains a host
assumption. No key, signature, login or credential assumption is used to
derive the accounting results. Authenticating the caller and supplying the
actual policy and ordering remain external obligations.

[FarmCalls](FARM_CALLS.md) supplies this trace from whole requests, checking
recorded owners and retaining the position name after full withdrawal.

[The kernel test](../tests/test_farm_journal.py) checks two stakers, two
reward payments, a withdrawal and seven ordered rows. Two identical
deposits have different policies. Reversing them causes a refusal since
the second grant requires the first deposit's balance. The test also
checks that omitting the withdrawal root fails the inventory condition.
