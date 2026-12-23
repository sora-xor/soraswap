/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueStore
import SoraSwap.FeeDraft

/-! Project a validated authority quote into exact scoped balance keys.
The available amount has already excluded the ledger reserve. The live
queue demand is additional and is measured at reserve time. -/
namespace SoraSwap.QueueAuthority

open SigningFiles (Bytes)
open QueueRows (Resource make keys cost total)
open QueueStore (Quote Store Valid reserve release)
open FeeFunding (Reserve bucket slot available)
open FeeLedger (Layout)
open FeeDraft (components)
open FeeLimits (Bill)
open Ledger (State)
open ManifestFees (Intent)

variable {n : Nat}

def key (a : Bytes) (w : Fin n) : Resource := .authority a w.val

def project (f : Bytes → Fin n → Nat) : Resource → Nat
  | .authority a i => if h : i < n then f a ⟨i,h⟩ else 0
  | _ => 0

def account (l : Layout n) (s : State n) (r : Reserve n) (b : Bill) : Quote :=
  ⟨make ((components b).map fun x => key x.asset (slot l x.kind))
      (project fun a w => bucket l a w (components b)),
    project fun a w => (available (s.balance (l.index a) w) (r a w)).getD 0⟩

variable {l : Layout n} {s u : State n} {r : Reserve n} {b actual : Bill}
  {a : Bytes} {w : Fin n} {p q : Store} {i : Nat}

theorem selected :
    key a w ∈ keys (account l s r b).charges ↔
      ∃ x ∈ components b, x.asset = a ∧ slot l x.kind = w := by
  simp [account,QueueRows.contains,key,Fin.ext_iff]

theorem only (k : Resource) (mem : k ∈ keys (account l s r b).charges) :
    ∃ x ∈ components b, k = key x.asset (slot l x.kind) := by
  simpa [account,QueueRows.contains,eq_comm] using mem

theorem amount (l : Layout n) (s : State n) (r : Reserve n) (b : Bill) (a : Bytes) (w : Fin n) :
    cost (account l s r b).charges (key a w) = bucket l a w (components b) := by
  by_cases used : 0 < bucket l a w (components b)
  · have mem := (selected (s := s) (r := r)).mpr (FeeFunding.witness used)
    rw [account,QueueRows.contains] at mem
    rw [account,QueueRows.read,ite_eq_left mem]
    simp [key,project]
  · have eq := Nat.eq_zero_of_not_pos used
    simp [account,QueueRows.read,key,project,eq]

theorem limits (l : Layout n) (s : State n) (r : Reserve n) (b : Bill) (a : Bytes) (w : Fin n) :
    (account l s r b).limit (key a w) =
      (available (s.balance (l.index a) w) (r a w)).getD 0 := by
  simp [account,project,key]

theorem partition (valid : Valid p) (ok : reserve p i (account l s r b) = some q)
    (mem : key a w ∈ keys (account l s r b).charges)
    (funding : FeeFunding.check l s r (components b)) :
    r a w + total q.live (key a w) ≤ s.balance (l.index a) w := by
  have le := (QueueStore.bounded valid ok mem).2
  rw [limits] at le
  obtain ⟨x,member,asset,slotEq⟩ := selected.mp mem
  have sufficient := (FeeFunding.exact ..).mp (List.all_eq_true.mp funding x member)
  rw [asset,slotEq] at sufficient
  unfold available at le
  split at le
  · simp at le; omega
  · split at le <;> simp at le <;> omega

theorem charged {h : FeeDraft.Host n} {initial signed : Intent}
    (priced : FeeDraft.quote h initial = some (signed,b))
    (covered : FeeLimits.allowed signed.limits actual)
    (a : Bytes) (w : Fin n) :
    FeeLedger.paid (h.layout b) none actual a w ≤
      cost (account (h.layout b) h.state h.reserved b).charges (key a w) := by
  obtain ⟨_,_,same,ordered,_⟩ := FeeDraft.confirmed priced
  rw [amount,← same]
  exact FeeFunding.spent ordered covered _ _ _

theorem after_payment {h : FeeDraft.Host n} {initial signed : Intent} {auth : Ledger.Admit n}
    (priced : FeeDraft.quote h initial = some (signed,b))
    (valid : Valid p)
    (ok : reserve p i (account (h.layout b) h.state h.reserved b) = some q)
    (covered : FeeLimits.allowed signed.limits actual)
    (move : Ledger.run auth h.state (FeeLedger.ops (h.layout b) none actual) = some u)
    (mem : key a w ∈ keys (account (h.layout b) h.state h.reserved b).charges) :
    h.reserved a w + total (release q i).live (key a w) ≤ u.balance ((h.layout b).index a) w := by
  have limit := partition valid ok mem (FeeDraft.confirmed priced).2.2.2.2.funding
  have spent := charged priced covered a w
  have eq := (FeeLedger.accounting move a w).1
  have sum := (QueueStore.accounted valid ok (key a w)).1
  rw [(QueueStore.rollback valid ok).2.1]
  omega

end SoraSwap.QueueAuthority
