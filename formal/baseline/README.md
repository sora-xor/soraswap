# Retained baseline sources

Some Lean modules prove facts about contract images that an earlier Kotodama
compiler produced. The current compiler cannot rebuild those images. The
sources below are the exact contracts that those images were compiled from.
They are evidence for the old proofs. Nothing compiles, lints or deploys them.

| File | Current contract | Proof modules | Why the source changed |
| --- | --- | --- | --- |
| `epoch_auction.ko` | `contracts/batch_amm/epoch_auction.ko` | `AuctionLoop`, `AuctionReads`, `AuctionCrossing`, `AuctionSweep`, `AuctionFinish`, `AuctionPersist`, `AuctionEntry`, `AuctionScales`, `AuctionDispatch` | The close ran out of memory with about five orders. It now resumes across calls. |
| `market.ko` | `contracts/rwa/market.ko` | `CodeRwa*` | Redemptions now take the holder's minimum payout. |
| `manager.ko` | `contracts/vaults/manager.ko` | `CodeVault*` | Deposits now refuse shares issued outside the vault. |
| `policy_manager.ko` | `contracts/cover/policy_manager.ko` | `CodeCover*` | The backlog is recorded above the scan cap, and the per-tick limit is lower. |

The images themselves are kept outside git in `artifacts/baseline`, with the
layout of `artifacts/compiled`. Tests of a retired image are skipped if it is
not there, and `make verify-lean` leaves out the auction image checks. Do not
delete that directory: the images cannot be built again. `artifacts/compiled`
holds only the current build.

A theorem in one of these modules is about the retired image only. Do not cite
it as evidence for a contract that is deployed today. The current images are
covered by the `CodeC10*`, `CodeEpoch*` and `CodeFill*` modules, which
`make verify-lean-c10` binds to a fresh build of `contracts/`.

`CodeRwa*` proves agreement with the current `Redemption` model only for
requests whose minimum payout is zero (`CodeRwaSelect.Plain`), because the
retired image has no such parameter.
