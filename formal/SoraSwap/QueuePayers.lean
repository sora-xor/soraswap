/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueSigner
import SoraSwap.QueueLifecycle
import SoraSwap.SponsorTrace

/-! Publication of direct account fees with changing payers. Each row
uses its own admission snapshot. Only the asset and ownership mapping
must remain stable. The principal trace excludes trade and pin storage. -/
namespace SoraSwap.QueuePayers

open SigningFiles (Bytes)
open QueueRows (total cost)
open QueueStore (Store Valid release)
open QueueAuthority (key account)
open Ledger (State)
open FeeLedger (Layout Owned paid received ops)
open FeeLimits (Bill)

variable {n : Nat}

structure Row (n : Nat) where
  id : Nat
  who : Bytes
  intent : ManifestFees.Intent
  layout : Layout n
  snapshot : State n
  reserved : FeeFunding.Reserve n
  quote : Bill
  actual : Bill
  auth : Ledger.Admit n

def charges (x : Row n) := (account x.layout x.snapshot x.reserved x.quote).charges

structure Paid (l : Layout n) (s : Store) (b : State n) (x : Row n) (c : State n) : Prop where
  assets : x.layout.index = l.index
  owners : x.layout.owner = l.owner
  authority : x.intent.sponsor = none
  signed : ManifestFees.Canonical x.intent.limits
  owned : Owned x.layout x.who none
  ceiling : FeeLimits.allowed x.intent.limits x.quote
  funding : FeeFunding.check x.layout x.snapshot x.reserved (FeeDraft.components x.quote)
  held : s.live.lookup x.id = some (charges x)
  covered : FeeLimits.allowed (FeeDraft.components x.quote) x.actual
  movement : Ledger.run x.auth b (ops x.layout none x.actual) = some c

inductive Batch (l : Layout n) : Store → State n → List (Row n) → State n → Prop
  | nil (s b) : Batch l s b [] b
  | cons {s b mid c x xs} : Paid l s b x mid → Batch l (release s x.id) mid xs c →
      Batch l s b (x :: xs) c

def publish (s : Store) (xs : List (Row n)) := QueueLifecycle.clear s (xs.map Row.id)
def spent (a : Bytes) (w : Fin n) (x : Row n) := paid x.layout none x.actual a w
def credit (a : Bytes) (w : Fin n) (x : Row n) := received x.layout none x.actual a w
def burned (a : Bytes) (x : Row n) := FeeLimits.part x.actual.nexusAsset a x.actual.nexusAmount
def trace (xs : List (Row n)) := xs.flatMap fun x => ops x.layout none x.actual

variable {s : Store} {b c : State n} {l : Layout n} {x : Row n} {xs : List (Row n)}

theorem ceilings (ok : Paid l s b x c) (a : Bytes) (w : Fin n) :
    spent a w x ≤ cost (charges x) (key a w) ∧
    cost (charges x) (key a w) ≤ FeeFunding.bucket x.layout a w x.intent.limits := by
  rw [charges,QueueAuthority.amount]
  refine ⟨FeeFunding.spent (FeeDraft.ordered x.quote) ok.covered x.layout a w,?_⟩
  rw [QueueSigner.amount]
  exact FeeFunding.spent ok.signed ok.ceiling _ _ _

theorem payer (ok : Paid l s b x c) (a : Bytes) (w : Fin n) (other : l.owner w ≠ x.who) :
    spent a w x = 0 := by
  have gas : w ≠ x.layout.gasPayer := by
    intro e
    exact other (by rw [e,← ok.owners,ok.owned.2.1])
  have root : w ≠ x.layout.nexusPayer := by
    intro e
    exact other (by rw [e,← ok.owners,ok.owned.2.2])
  simp [spent,paid,FeeLedger.storage,gas,root]

theorem replay (ok : Batch l s b xs c) :
    Ledger.run SponsorTrace.replay b (trace xs) = some c := by
  induction ok with
  | nil => rfl
  | cons h _ ih => exact SponsorTrace.append h.movement ih

theorem economic (ok : Batch l s b xs c) (valid : Valid s) (a : Bytes) (w : Fin n) :
    total (publish s xs).live (key a w) + (xs.map (spent a w)).sum ≤ total s.live (key a w) ∧
    c.balance (l.index a) w + (xs.map (spent a w)).sum =
      b.balance (l.index a) w + (xs.map (credit a w)).sum ∧
    c.supply (l.index a) + (xs.map (burned a)).sum = b.supply (l.index a) := by
  induction ok with
  | nil => simp [publish,QueueLifecycle.clear]
  | @cons s b mid c x xs h _ ih =>
    have tail := ih (QueueStore.released valid x.id)
    have limit := (ceilings h a w).1
    have chargesEq := (QueueStore.returned valid h.held (key a w)).1
    have movement := FeeLedger.accounting h.movement a w
    rw [h.assets] at movement
    rw [show publish s (x :: xs) = publish (release s x.id) xs from rfl]
    simp only [List.map_cons,List.sum_cons,spent,credit,burned] at limit tail ⊢
    omega

theorem protected_limits (ok : Batch l s b xs c) (valid : Valid s)
    {a : Bytes} {w : Fin n} {floor : Nat}
    (start : total s.live (key a w) + floor ≤ b.balance (l.index a) w) :
    total (publish s xs).live (key a w) + floor + (xs.map (credit a w)).sum ≤
      c.balance (l.index a) w := by
  have bound := economic ok valid a w
  omega

end SoraSwap.QueuePayers
