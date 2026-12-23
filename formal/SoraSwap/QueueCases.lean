/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueuePrivacy
import SoraSwap.QueueLease
import SoraSwap.QueueSigner
import SoraSwap.QueuePublication
import SoraSwap.SponsorCases

/-! Synthetic queue, with rank IDs and scale-28 units. The transaction
maximum covers one request. Block and epoch budgets constrain competing
requests. The optional lease cases exercise supplied selections only. -/
namespace SoraSwap.QueueCases

open SigningFiles (Bytes)
open QueueRows (Resource total cost)
open QueueStore (Quote Store empty accepts release)
open QueueLifecycle (Action Result run)
open SponsorCases (user cell book)
open FeeLimits (Bill)

set_option maxRecDepth 4096
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4096

def budget : SponsorCapacity.Budget := ⟨10,6,10,13,6,2⟩
def terms : SponsorCapacity.Terms :=
  ⟨fun a => a == [1],fun _ _ _ => some budget⟩
def opening := book (cell 15 0 0 0)
def bill (q : Nat) : Bill := ⟨[1],q - 1,[1],1⟩
def sponsor (who : Bytes) (revision height amount : Nat) : Quote :=
  QueueSponsor.direct terms {user with user := who,revision,height} opening (bill amount)
def first := sponsor [1] 7 11 6
def second := sponsor [2] 8 11 4
def queued := (run empty [.enqueue 5 first true,.enqueue 3 second true]).1

theorem unordered (rs : QueueRows.Rows) (k : Resource) :
    total rs k = (rs.filterMap fun x => x.2.lookup k).sum := by
    have perm : (QueueRows.ordered rs).Perm rs := List.mergeSort_perm ..
    have filtered := perm.filterMap fun x => x.2.lookup k
    exact QueueRows.sum_perm filtered

theorem split :
    total queued.live (.vault [2] [1]) = 10 ∧
    total queued.live (.window [2] [1] (.block 11)) = 10 ∧
    total queued.live (.window [2] [1] (.program 1)) = 10 ∧
    total queued.live (.window [2] [1] (.user 1 [1])) = 6 ∧
    total queued.live (.window [2] [1] (.user 1 [2])) = 4 := by
  simp only [unordered]
  decide +kernel

theorem overlap :
    accepts queued 8 (sponsor [3] 9 11 1) = false ∧
    accepts queued 8 (sponsor [1] 7 12 1) = false ∧
    accepts queued 8 (sponsor [3] 9 12 3) = true ∧
    accepts queued 8 (sponsor [1] 9 21 4) = false ∧
    accepts queued 8 (sponsor [1] 9 21 3) = true := by
  decide +kernel

theorem retry :
    (run empty [.enqueue 5 first true,.enqueue 5 second true,.enqueue 3 second false,
      .enqueue 3 second true,.retire [5,5,99],.enqueue 5 first true]).2 =
      [.queued,.refused,.conflict,.queued,.retired,.queued] := by
  decide +kernel

def account := QueueAuthority.account FeeCases.layout SponsorCases.opening.ledger
  (fun _ _ => 3) (bill 6)

theorem balances :
    cost account.charges (.authority [1] 0) = 6 ∧
    account.limit (.authority [1] 0) = 11 ∧
    accepts queued 8 account = true ∧
    (run empty [.enqueue 1 account true,.enqueue 2 account true,.retire [1],
      .enqueue 2 account true]).2 = [.queued,.refused,.retired,.queued] := by
  decide +kernel

def pair : Bill := ⟨[1],3,[3],2⟩
def pairBase := QueueSponsor.direct terms user
  (fun _ _ => cell 15 0 0 0) pair
def leases (left right : Nat) : List QueueLease.Selection :=
  [⟨[1],[7],left⟩,⟨[3],[7],right⟩]

theorem leased :
    QueueLease.valid pair (leases 5 5) = true ∧
    QueueLease.valid pair (leases 5 4) = false ∧
    QueueLease.valid pair [⟨[2],[7],5⟩] = false ∧
    cost (QueueLease.append pairBase pair (leases 5 5)).charges (.lease [7]) = 5 ∧
    accepts empty 7 (QueueLease.append pairBase pair (leases 4 4)) = false := by
  decide +kernel

theorem progress :
    (queued.index (.vault [2] [1])).count = 2 ∧
    (queued.index (.vault [2] [1])).cached = some 10 ∧
    ((release queued 3).index (.vault [2] [1])).cached = some 6 ∧
    ((release (release queued 5) 3).index (.vault [2] [1])) = QueueCache.empty := by
  decide +kernel

end SoraSwap.QueueCases
