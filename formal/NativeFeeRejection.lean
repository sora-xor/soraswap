/- SPDX-License-Identifier: Apache-2.0 -/
import NativeTransactionFees
import SoraSwap.RejectionBinding

/-! Reconcile a terminal rejection with the native ledger. Only the
surviving fee events are replayed. The initial state follows rollback
of the business overlay and any separate penalty settlement. -/
namespace SoraSwap.NativeFeeRejection

open SigningFiles (Bytes)
open RejectionDelivery (Observation Bound Posted)
open RejectionOutput (Report)
open RejectionOverlay (Posting)
open NativeTransactionFees (wallet)
open NativeScale (Matches Ready)
open ManifestFees (total)

variable {n : Nat} {m : NativeScale.Layout n} {z : Observation n} {y : Report n}
    {w v : Iroha.Ledger} {p : Posting n}

def events (m : NativeScale.Layout n) (z : Observation n) (y : Report n) :=
  match y.paid with
  | none => []
  | some b => NativeTransactionFees.events m z.layout none b

structure Reconciled (m : NativeScale.Layout n) (z : Observation n) (y : Report n)
    (w v : Iroha.Ledger) : Prop where
  initial : Matches m z.initial w
  final : Matches m y.ledger v
  accounts : v.account = w.account
  cells : ∀ a i, let k := m.key (z.layout.index a) i
    v.bal k = NativeStored.cell (y.ledger.balance (z.layout.index a) i)
      ((events m z y).foldl (NativeStored.flag k) (w.bal k).isSome)
  supply : ∀ a, v.supply (m.id (z.layout.index a)) + RejectionAudit.asset z.layout y.output.receipt a =
    w.supply (m.id (z.layout.index a))
  limit : ∀ a, wallet m z.layout z.source.authority a w ≤
    wallet m z.layout z.source.authority a v + total a z.source.intent.limits
  other : ∀ i, z.layout.owner i ≠ z.source.authority → ∀ a,
    w.amount (m.key (z.layout.index a) i) ≤ v.amount (m.key (z.layout.index a) i)

theorem posted (ok : Bound z y) (paid : Posted z y p) (prior : Matches m z.initial w)
    (native : Iroha.replay (events m z y) w = .ok v) :
    NativeTransactionFees.Receipt m z.layout z.source.authority none p.bill z.source.intent.limits
      z.initial y.ledger w v := by
  obtain ⟨allowed,_,run⟩ := RejectionWrites.exact.mp paid.funded.writes
  rw [events,paid.actual] at native
  rw [paid.after]
  exact NativeTransactionFees.reconcile prior run native ok.payer ok.canonical allowed

theorem empty (ok : Bound z y) (unpaid : y.paid = none) (m : NativeScale.Layout n)
    (w : Iroha.Ledger) : events m z y = [] ∧ Iroha.replay (events m z y) w = .ok w ∧
      y.ledger = z.initial ∧ y.controller = none ∧ y.output.receipt = none := by
  rcases (RejectionDelivery.reported ok).2 with ⟨ledger,ctrl,fee,_⟩ | ⟨p,paid⟩
  · rw [events,unpaid]
    exact ⟨rfl,rfl,ledger,ctrl,fee⟩
  · rw [paid.actual] at unpaid; contradiction

theorem reconcile (ok : Bound z y) (prior : Matches m z.initial w)
    (native : Iroha.replay (events m z y) w = .ok v) : Reconciled m z y w v := by
  obtain ⟨safe,split⟩ := RejectionDelivery.reported ok
  have agree : Matches m y.ledger v ∧ v.account = w.account := by
    rcases split with no | ⟨p,paid⟩
    · rw [(empty ok no.2.2.2 m w).2.1] at native
      cases native
      rw [no.1]
      exact ⟨prior,rfl⟩
    · have h := posted ok paid prior native
      exact ⟨h.matchesEnd,h.accounts⟩
  obtain ⟨last,accounts⟩ := agree
  refine ⟨prior,last,accounts,?_,?_,?_,?_⟩
  · intro a i
    dsimp only
    rw [NativeStored.balance native,last.balances]
  · intro a
    rw [last.supply,prior.supply]
    exact safe.burned a
  · intro a
    rw [NativeTransactionFees.wallet_eq prior,NativeTransactionFees.wallet_eq last]
    exact safe.loss a
  · intro i other a
    rw [prior.balances,last.balances]
    exact safe.others i other a

theorem realize {auth : Ledger.Admit n} (ok : Bound z y) (prior : Matches m z.initial w)
    (safe : LedgerScale.Safe m.scale z.initial) (checked : z.auth = LedgerScale.checked m.scale auth)
    (ready : ∀ b, y.paid = some b → ∀ o ∈ FeeLedger.ops z.layout none b, Ready m w o) :
    ∃ v, Iroha.replay (events m z y) w = .ok v ∧ Reconciled m z y w v := by
  have existsReplay : ∃ v, Iroha.replay (events m z y) w = .ok v := by
    rcases (RejectionDelivery.reported ok).2 with no | ⟨p,paid⟩
    · exact ⟨w,(empty ok no.2.2.2 m w).2.1⟩
    obtain ⟨allowed,_,run⟩ := RejectionWrites.exact.mp paid.funded.writes
    rw [checked] at run
    obtain ⟨v,live,_⟩ := NativeTransactionFees.positive prior safe (by simp)
      (ready _ paid.actual) run ok.payer ok.canonical allowed
    rw [events,paid.actual]
    exact ⟨v,live⟩
  obtain ⟨v,live⟩ := existsReplay
  exact ⟨v,live,reconcile ok prior live⟩

theorem burn {a : Bytes} (ok : Bound z y) (agreed : Reconciled m z y w v)
    (less : v.supply (m.id (z.layout.index a)) < w.supply (m.id (z.layout.index a))) :
    ∃ r, y.output.receipt = some r ∧ r.asset = a ∧ 0 < r.value ∧
      v.supply (m.id (z.layout.index a)) + r.value = w.supply (m.id (z.layout.index a)) ∧
      RejectionReceipt.Valid z.source z.terminal.sizes.receipt r ∧
      r.space = z.source.owner.space ∧ r.lane = z.source.owner.lane := by
  have eq := agreed.supply a
  rw [agreed.initial.supply,agreed.final.supply] at less
  obtain ⟨r,h,id,pos⟩ := RejectionAudit.burn_witness (RejectionDelivery.reported ok).1 (id := a) less
  change y.output.receipt = some r at h
  obtain ⟨_,_,valid,space,lane,_⟩ := RejectionDelivery.retained ok h
  exact ⟨r,h,id,pos,by simpa [RejectionAudit.asset,h,id] using eq,valid,space,lane⟩

open RejectionSequence (Row Chain Plan position cap)
open Ledger (State)

def trace (m : NativeScale.Layout n) (rows : List (Row n)) :=
  rows.flatMap fun r => events m r.input r.result

variable {s t : State n} {f g : Plan} {l : FeeLedger.Layout n} {rows : List (Row n)}

theorem replay (ok : Chain l f s rows g t) (prior : Matches m s w)
    (live : Iroha.replay (trace m rows) w = .ok v) : Matches m t v ∧ v.account = w.account := by
  induction ok generalizing w with
  | nil => cases live; exact ⟨prior,rfl⟩
  | @next f s r rs g t h tail ih =>
    rw [trace,List.flatMap_cons,Iroha.replay_append] at live
    cases first : Iroha.replay (events m r.input r.result) w with
    | error e => simp [first] at live
    | ok mid =>
      rw [first] at live
      rw [← h.before] at prior
      have front := reconcile h.linked prior first
      obtain ⟨last,accounts⟩ := ih front.final live
      exact ⟨last,accounts.trans front.accounts⟩

theorem sequence (ok : Chain l f s rows g t) (prior : Matches m s w)
    (live : Iroha.replay (trace m rows) w = .ok v) (who a : Bytes) :
    (rows.map position).Nodup ∧
    (∀ r ∈ rows, f (position r) = some r.input.source ∧ g (position r) = none) ∧
    wallet m l who a w ≤ wallet m l who a v + (rows.map (cap who a)).sum ∧
    v.supply (m.id (l.index a)) + (rows.map (RejectionSequence.burn a)).sum =
      w.supply (m.id (l.index a)) := by
  have last := (replay ok prior live).1
  rw [NativeTransactionFees.wallet_eq prior,NativeTransactionFees.wallet_eq last,
    prior.supply,last.supply]
  refine ⟨RejectionSequence.unique ok,?_,(RejectionSequence.aggregate ok who a).2⟩
  intro r mem
  exact ⟨RejectionSequence.admitted ok mem,by
    rw [RejectionSequence.consumed ok,ite_eq_left (List.mem_map_of_mem mem)]⟩

theorem signed {xs : List RejectionBinding.External} (ok : Chain l f s rows g t)
    (approvals : RejectionBinding.SignedRows rows xs) (prior : Matches m s w)
    (live : Iroha.replay (trace m rows) w = .ok v) (who a : Bytes) :
    rows.length = xs.length ∧ (rows.map position).Nodup ∧
    wallet m l who a w ≤ wallet m l who a v + (xs.map (RejectionBinding.ceiling who a)).sum ∧
    ∀ (i : Nat) (r : Row n), rows[i]? = some r → ∀ receipt : RejectionReceipt.Receipt, r.result.output.receipt = some receipt →
      ∃ x : RejectionBinding.External, xs[i]? = some x ∧ RejectionBinding.Signed x ∧
        receipt.entry = CallPayload.transactionId x.raw ∧
        receipt.bytes = x.frame.payload.length + x.frame.witness.length ∧
        receipt.payer = .account x.authority ∧
        FeeLimits.covers x.intent.limits ⟨.nexus,receipt.asset,receipt.value⟩ = true := by
  obtain ⟨unique,_,cap,_⟩ := sequence ok prior live who a
  refine ⟨RejectionBinding.length approvals,unique,
    Nat.le_trans cap (Nat.add_le_add_left (RejectionBinding.aggregate approvals who a) _),?_⟩
  intro i r slot fee paid
  obtain ⟨x,pos,auth,bound,_⟩ := RejectionBinding.evidence ok approvals slot
  obtain ⟨entry,bytes,payer,limit,_⟩ := RejectionBinding.receipt bound paid
  exact ⟨x,pos,auth,entry,bytes,payer,limit⟩

end SoraSwap.NativeFeeRejection

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeFeeRejection.posted, `SoraSwap.NativeFeeRejection.empty,
      `SoraSwap.NativeFeeRejection.reconcile, `SoraSwap.NativeFeeRejection.realize,
      `SoraSwap.NativeFeeRejection.burn, `SoraSwap.NativeFeeRejection.replay,
      `SoraSwap.NativeFeeRejection.sequence, `SoraSwap.NativeFeeRejection.signed] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked native rejection events, limits and receipt-backed burns"
