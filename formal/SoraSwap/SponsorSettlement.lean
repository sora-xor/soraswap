/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SponsorReceipt
import SoraSwap.SponsorPool
import SoraSwap.RejectionAudit

/-! Join the sponsor vault, physical custody operations and Nexus
evidence. Success uses the open meter. Rejection supplies the checked
direct work and gas from its closed meter. -/
namespace SoraSwap.SponsorSettlement

open SigningFiles (Bytes)
open SponsorPayment (Store Host Paid post)
open SponsorReceipt (Selection request issue selected)
open FeeLimits (Bill charges part)
open FeeSchedule (Meter)
open RejectionSource (Source)
open RejectionWrites (Preparation ready)
open RejectionReceipt (Receipt)

variable {n : Nat}

structure Result (n : Nat) where
  store : Store n
  bill : Bill
  receipt : Option Receipt

def execute (h : Host n) (x : Source) (d : Selection) (s : Store n)
    (r : Preparation) (m : Meter) (b : Bill) : Option (Result n) := do
  if m.bytes != x.bytes || !ready x r b then none else
    let u ← post h (request x d) s b
    return ⟨u,b,issue x d m b⟩

def success (h : Host n) (x : Source) (d : Selection) (s : Store n)
    (r : Preparation) (m : Meter) (skip : Bool) (controller : Nat) :=
  (SponsorReceipt.price x skip controller m).bind (execute h x d s r m)

variable {h : Host n} {x : Source} {d : Selection} {s : Store n}
    {r : Preparation} {m : Meter} {b : Bill} {y : Result n}

structure Completed (h : Host n) (x : Source) (d : Selection) (s : Store n)
    (r : Preparation) (m : Meter) (y : Result n) : Prop where
  bytes : m.bytes = x.bytes
  prepared : ready x r y.bill
  paid : Paid h (request x d) s y.bill y.store
  issued : y.receipt = issue x d m y.bill
  priced : y.bill.nexusAmount ≠ 0 → FeeSchedule.nexus x.rates m = some y.bill.nexusAmount

theorem exact (ok : execute h x d s r m b = some y)
    (priced : b.nexusAmount ≠ 0 → FeeSchedule.nexus x.rates m = some b.nexusAmount) :
    y.bill = b ∧ Completed h x d s r m y := by
  unfold execute at ok
  split at ok
  · contradiction
  rename_i pass
  simp at pass
  obtain ⟨u,paid,res⟩ := Option.bind_eq_some_iff.mp ok
  cases res
  exact ⟨rfl,pass.1,pass.2,SponsorPayment.exact.mp paid,rfl,priced⟩

theorem completed {skip : Bool} {controller : Nat}
    (ok : success h x d s r m skip controller = some y)
    (rates : FeeSchedule.policy x.rates) :
    Completed h x d s r m y ∧ SponsorReceipt.price x skip controller m = some y.bill := by
  obtain ⟨b,quote,paid⟩ := Option.bind_eq_some_iff.mp ok
  have priced : b.nexusAmount ≠ 0 → FeeSchedule.nexus x.rates m = some b.nexusAmount := by
    intro nonzero
    have present : issue x d m b = some (SponsorReceipt.make x d m b) := by
      simp [issue,nonzero]
    exact (SponsorReceipt.root rates quote present).2
  obtain ⟨eq,done⟩ := exact paid priced
  exact ⟨done,by rw [eq]; exact quote⟩

theorem receipt {v : Receipt} (ok : Completed h x d s r m y)
    (rates : FeeSchedule.policy x.rates) (seen : y.receipt = some v) :
    SponsorReceipt.Valid x r.frame v ∧ v.payer = .program d.program ∧
    v.revision = some d.revision ∧ v.space = x.owner.space ∧ v.lane = x.owner.lane ∧
    v.rates = x.rates ∧ v.instructions = m.instructions ∧ v.gas = FeeSchedule.gas m ∧
    v.asset = y.bill.nexusAsset ∧ v.value = y.bill.nexusAmount := by
  have present := ok.issued.symm.trans seen
  obtain ⟨amount,fields⟩ := SponsorReceipt.fields present
  have prepared := ok.prepared
  simp [ready,Nat.ne_of_gt amount,and_assoc] at prepared
  have sel : selected x d := beq_iff_eq.mpr ok.paid.selected
  have pass := SponsorReceipt.valid sel rates (ok.priced (Nat.ne_of_gt amount)) ok.bytes
    (SponsorFlows.permission ok.paid.debits).1 (Nat.pos_of_ne_zero prepared.2.2.2.1)
    prepared.2.2.2.2 present
  exact ⟨SponsorReceipt.exact.mp pass,fields⟩

theorem supply (ok : Completed h x d s r m y) (a : Bytes) :
    y.store.ledger.supply (h.layout.index a) + RejectionAudit.asset h.layout y.receipt a =
      s.ledger.supply (h.layout.index a) := by
  have eq := (FeeLedger.accounting ok.paid.movement a h.layout.gasPayer).2
  rw [ok.issued,issue]
  split
  · rename_i zero
    simpa [part,zero,RejectionAudit.asset] using eq
  · simpa [RejectionAudit.asset,SponsorReceipt.make,RejectionReceipt.make,h.layout.faithful,part]
      using eq

theorem signed_total (ok : Completed h x d s r m y) (canon : ManifestFees.Canonical x.intent.limits)
    (a : Bytes) :
    (y.store.book d.program a).vault + ManifestFees.total a (charges y.bill) =
      (s.book d.program a).vault ∧
    ManifestFees.total a (charges y.bill) ≤ ManifestFees.total a x.intent.limits ∧
    (∀ i, h.layout.owner i ≠ h.custody →
      s.ledger.balance (h.layout.index a) i ≤ y.store.ledger.balance (h.layout.index a) i) := by
  have h₁ := SponsorFlows.bounded ok.paid.debits canon a
  refine ⟨h₁.1,h₁.2.1,?_⟩
  intro i other
  rw [SponsorPayment.user ok.paid other]
  exact Nat.le_add_right ..

end SoraSwap.SponsorSettlement
