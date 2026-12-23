# Fee reservations during State publication

The [serialized store proof](FEE_QUEUE.md) checks a list of operations.
This extension derives such a list from interleaved steps. It covers
state-bound admissions, journaled State writes and pending cleanup
on one attached State and Queue. A read can span several writer
steps. A provisional reservation can fail at FIFO insertion. Cleanup
can retire an entry before the publisher reaches its fee sweep.

## Visibility of a committed State

The [generation proof](SoraSwap/QueueClock.lean) checks the two
increments of the 64-bit State generation. The starting value must
be even and both increments must fit. The final even value
`18446744073709551614` allows a stable read and no further writer.
In Rust an invalid writer start triggers an invariant panic. Lean
represents that refusal by absence of a successful transition.

A [view attempt](SoraSwap/QueueSnapshot.lean) reads the tip, World
and transaction membership at separate times. Any number of modeled
writer steps can fall between the reads. Starting and ending at the
same even generation forces all intermediate State values to agree.
An intervening odd generation forces retry. The proof assumes that
the observed operations respect their actual order on one State
instance. It excludes a restart that resets the counter.

## Order of fee operations

The [transition system](SoraSwap/QueueGate.lean) uses a phase for
the owner of the lane lock, with separate steps for the push/remove
lock and operations on the fee store. The following table gives the
point where each change takes effect in the serialized history.

| Operation | Point used by the proof | Other work allowed |
| --- | --- | --- |
| Admission with sufficient capacity | Successful pending FIFO insertion | Cleanup can run before the push/remove lock. |
| Refusal at the fee store | Failed reservation | No new hold is published. |
| FIFO conflict | Release of the provisional hold | The pending mutation lock excludes other removals until rollback. |
| Pending cleanup | Release for one entrypoint hash | A publisher can be between State field writes. |
| Publication with a nonempty fee journal | Release of the entire hash list under one fee mutex guard | Another cleanup can run before or after that interval. |

[Ownership](SoraSwap/QueueOwnership.lean) ties each provisional
hold to its original successful reservation. [Atomicity](SoraSwap/QueueAtomic.lean)
proves equality of the fee results and logical State and fee store
at every prefix. The logical store hides a provisional hold until the
FIFO decision. The logical State changes at the journal sweep. A
validated reader cannot see the intermediate membership, balance or
tip while the generation is odd. Waiting, notifications and other
steps without fee effects are silent in this history.

## When a quote can be reused

A state-bound admission takes the lane lock before sampling its view
and keeps it through fee reservation. A publication releasing a
nonempty network journal takes the same lock or reuses its earlier
autoscale guard. Even a batch reusing the same lane view performs
separate queue insertions. [Freshness](SoraSwap/QueueFresh.lean)
proves that replay with the **current** State produces identical
results for these interleavings, starting without an old view.

An empty or absent journal need not acquire that lock. The model also
allows a completed State write without fee retirement between sampling
and admission. Replay with current State still agrees if the candidate
remains uncommitted and the charge map and requested limits agree.
The unconditional replay theorem uses the actual sampled quote.

The [executable cases](SoraSwap/QueueSchedule.lean) check both the
limit and the guarantee.

* With a sampled allowance of 10, an independent State write that
  lowers the allowance to 4 makes a request for 6 pass at the sampled
  price and fail at the current price. This is a synthetic State
  change. Whether a particular empty journal permits such a change
  depends on the host.
* A backed mixed batch with 20 units includes a direct payment of 6
  and a program payment of 9. Ordinary cleanup removes the first ID
  before the journal and tries again after it. The journal also
  includes an unrelated ID. Both holds retire, combined backing
  holds and exactly one journal sweep occurs.

## Cleanup and payment

[Window extraction](SoraSwap/QueueWindow.lean) finds the first
completed writer interval in an execution that returns to an idle
lane. It contains exactly one journal sweep, even if a key appears
more than once. [Cleanup](SoraSwap/QueueCleanup.lean) moves all
independent releases after the sweep without changing the ordered
live rows or any next fee verdict. Cached representations may differ.

[Settlement](SoraSwap/QueueInterval.lean) uses the verified payment
batch and its holds at writer entry. Its IDs must all occur in the
journal. Extra IDs may retire without payment. The proof carries
combined custody, the direct debit bound, program floors and spending
windows through concurrent cleanup. [Native replay](NativeQueuePublication.lean)
reconciles the native balances, burns and signed wallet limits with
the actual remaining queue. It needs the matching ledger, fee-only
trace, authenticated signing evidence for direct wallet limits, and
the scale and destination assumptions of the [mixed proof](FEE_QUEUE.md#combined-custody).

[Committed membership](SoraSwap/QueueRetired.lean) prevents a charged
ID from appearing in a later verified batch while membership persists
and admissions use compatible views. The result applies only to
charges consuming a matching queue hold. No assertion about a second
independent payment outside the queue follows from a missing hold.

## Privacy and scope

The [two-run proof](SoraSwap/QueueInterference.lean) allows different
waits, hidden State fields, writer steps and unrelated fee data.
After hiding silent steps, the order of retirements and fee requests,
requested charge maps and capacities, candidate membership, projected
holds and FIFO outcomes must agree. The sequence of attempted fee
verdicts then agrees. This excludes timing, logs, notification counts,
public transaction data and process memory.

The [source guard](../scripts/check_queue_publication.py) checks the
generation owner and readers, physical guards, queue attachment,
ingress, retry and publication paths. The [comparison](../scripts/check_queue_clock.py)
checks 2,802 synthetic inputs in Python and [Lean](QueueClockVectors.lean).
The optional [Rust probe](../scripts/queue_clock.rs) executes the
reviewed generation guard and stability check with standard atomics
and a synthetic notification counter. It checks guard cleanup during
normal completion and synthetic unwinding. The full State publication
proof assumes normal completion. See the [commands](../README.md#commands).

The model assumes the original mutexes enforce exclusion, atomic
observations and guard destruction follow the reviewed protocol,
snapshots are faithful and IDs refer to the intended transactions.
It does not prove Rust memory ordering, thread scheduling, liveness,
recovery after an interrupted publication, remote dispatch, a caller's
pre-existing view, relay settlement or the security of platform keys.
A retry acknowledgment alone supplies no evidence of a fresh hold.
