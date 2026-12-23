/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.RejectionOrigin

/-! Accounting statement at the rejection boundary. An absent result
refers to the disposable overlay. This is not a claim that a deferred
transaction is final. A gas transfer alone has no Nexus receipt. -/
namespace SoraSwap.RejectionAudit

open SigningFiles (Bytes)
open RejectionSource (Source Attempt)
open RejectionMeter (Meter)
open RejectionOverlay (Controls Posting)
open RejectionOutput (Terminal Report Applied complete result)
open RejectionReceipt (Receipt)
open Ledger (State Admit)
open FeeOwner (balance)
open FeeLedger (Layout Owned)
open ManifestFees (Canonical total)

variable {n : Nat} {x : Source} {a : Attempt} {h : Controls} {p : Posting n}
  {l : Layout n} {auth : Admit n} {s : State n} {m : Meter} {r : Terminal} {y : Report n}

def asset (l : Layout n) (fee : Option Receipt) (id : Bytes) :=
  match fee with
  | none => 0
  | some v => if l.index v.asset = l.index id then v.value else 0

def retained (y : Option (Report n)) := y.bind fun d => d.output.receipt

structure Safe (l : Layout n) (x : Source) (s : State n) (out : Option (Report n)) : Prop where
  backing : Ledger.Backed s → Ledger.Backed (result s out)
  loss : ∀ id, balance l x.authority s id ≤
    balance l x.authority (result s out) id + total id x.intent.limits
  others : ∀ i, l.owner i ≠ x.authority → ∀ id,
    s.balance (l.index id) i ≤ (result s out).balance (l.index id) i
  burned : ∀ id, (result s out).supply (l.index id) + asset l (retained out) id =
    s.supply (l.index id)

theorem empty {out : Option (Report n)}
    (same : result s out = s) (none : retained out = none) : Safe l x s out := by
  constructor <;> simp [same,none,asset]

theorem detail (ok : Applied x a h l auth s m r y p) :
    (y.output.receipt = none ↔ p.bill.nexusAmount = 0) ∧
    y.output.origin = r.origin ∧ r.reservation.source = r.origin ∧
    y.output.bytes + r.reservation.budget.later ≤ r.reservation.budget.maxTotal := by
  obtain ⟨_,id,_,origin,_,_,size⟩ := RejectionOutput.accepted ok.reserved
  exact ⟨by simp [ok.retained,RejectionOutput.receipt,RejectionReceipt.emitted],origin,id,size⟩

theorem evidence (ok : Applied x a h l auth s m r y p) (valid : FeeSchedule.policy x.rates)
    {v : Receipt} (paid : y.output.receipt = some v) :
    RejectionReceipt.Valid x h.preparation.frame v ∧ v.space = x.owner.space ∧
    v.lane = x.owner.lane ∧ v.rates = x.rates ∧ v.gas = p.gas ∧
    v.instructions = p.work.count ∧ v.value = p.bill.nexusAmount ∧ v.asset = p.bill.nexusAsset := by
  exact RejectionWrites.evidence valid ok.funded.direct ok.funded.price ok.funded.writes
    (ok.retained.symm.trans paid)

theorem payment (ok : Applied x a h l auth s m r y p)
    (canon : Canonical x.intent.limits) (owned : Owned l x.authority none) :
    FeeOwner.Effects l x.authority none p.bill x.intent.limits s y.ledger := by
  obtain ⟨le,_,live⟩ := RejectionWrites.exact.mp ok.funded.writes
  rw [ok.after]
  exact FeeOwner.effects live owned canon le

theorem safe (canon : Canonical x.intent.limits) (owned : Owned l x.authority none)
    (a : Attempt) (h : Controls) (auth : Admit n) (s : State n) (m : Meter) (r : Terminal) :
    Safe l x s (complete x a h l auth s m r) := by
  cases done : complete x a h l auth s m r with
  | none => exact empty rfl rfl
  | some y =>
    rcases RejectionOutput.split_result done with same | ⟨p,ok⟩
    · exact empty same.1 same.2.2.1
    have effects := payment ok canon owned
    refine ⟨effects.backed,?_,?_,?_⟩
    · intro id
      simpa [FeeLedger.storage,result] using effects.loss id
    · intro i diff id
      change _ ≤ y.ledger.balance _ _
      rw [effects.other i diff id]
      exact Nat.le_add_right ..
    · intro id
      change y.ledger.supply _ + asset l y.output.receipt id = _
      rw [ok.retained,RejectionOutput.receipt,RejectionReceipt.emitted]
      split
      · rename_i zero
        simpa [zero,FeeLimits.part,asset] using effects.supply id
      · simpa [asset,RejectionReceipt.make,l.faithful,FeeLimits.part] using effects.supply id

theorem burn_witness {out : Option (Report n)} {id : Bytes} (ok : Safe l x s out)
    (less : (result s out).supply (l.index id) < s.supply (l.index id)) :
    ∃ v, retained out = some v ∧ v.asset = id ∧ 0 < v.value := by
  have eq := ok.burned id
  cases h : retained out with
  | none => simp [h,asset] at eq; omega
  | some v =>
    simp [h,asset,l.faithful] at eq
    exact ⟨v,rfl,by split at eq <;> grind⟩

theorem no_storage (ok : Applied x a h l auth s m r y p)
    (canon : Canonical x.intent.limits) (owned : Owned l x.authority none)
    (id : Bytes) (unquoted : total id x.intent.limits = 0) :
    balance l x.authority s id ≤ balance l x.authority y.ledger id := by
  simpa [FeeLedger.storage,unquoted] using (payment ok canon owned).loss id

end SoraSwap.RejectionAudit
