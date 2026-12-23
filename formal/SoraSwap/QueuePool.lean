/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueuePublication
import SoraSwap.SponsorCycle

/-! A program's live reservations compete for that program's claim.
They are not an additional asset. Carry the claim bounds through
published charges and then compare their sum with physical custody. -/
namespace SoraSwap.QueuePool

open SigningFiles (Bytes)
open QueueRows (total)
open QueueStore (Valid)
open QueuePublication (Batch publish)
open SponsorHistory (Row)
open SponsorPool (liabilities Backed held)

variable {n : Nat}

def demand (ps : List Bytes) (s : QueueStore.Store) (floor : Bytes → Bytes → Nat) (a : Bytes) :=
  (ps.map fun p => total s.live (.vault p a) + floor p a).sum

def covered (ps : List Bytes) (s : QueueStore.Store) (floor : Bytes → Bytes → Nat)
    (b : SponsorPayment.Store n) (a : Bytes) :=
  ∀ p ∈ ps, total s.live (.vault p a) + floor p a ≤ (b.book p a).vault

variable {ps : List Bytes} {s : QueueStore.Store} {floor : Bytes → Bytes → Nat}
  {b c : SponsorPayment.Store n} {a : Bytes} {l : FeeLedger.Layout n}
  {xs : List (Nat × Row n)}

theorem claims (ok : covered ps s floor b a) : demand ps s floor a ≤ liabilities ps b.book a := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    exact Nat.add_le_add (ok p List.mem_cons_self) (ih fun y mem => ok y (List.mem_cons_of_mem _ mem))

theorem retained (ok : Batch l ps s b xs c) (valid : Valid s)
    (start : covered ps s floor b a) : covered ps (publish s xs) floor c a := by
  intro p mem
  have available := start p mem
  have spend := (QueuePublication.residual ok valid p a (.block 0)).1
  omega

theorem physical (ok : Batch l ps s b xs c) (valid : Valid s)
    (unique : ps.Nodup) {reserve : Bytes → Nat} (pool : Backed l ps reserve b)
    (backing : Ledger.Backed b.ledger) (start : covered ps s floor b a) :
    demand ps (publish s xs) floor a + reserve a ≤ held l c a := by
  have backed := (SponsorHistory.backing (QueuePublication.posted ok) unique pool backing).1 a
  have enough := claims (retained ok valid start)
  omega

def events (xs : List (Nat × Row n)) := xs.map fun pair => SponsorCycle.Entry.fee pair.2

theorem cycle (ok : Batch l ps s b xs c) :
    SponsorCycle.History l ps b (events xs) c := by
  induction ok with
  | nil => exact .nil _
  | cons _ step _ ih => exact .cons (.fee step) ih

end SoraSwap.QueuePool
