/- SPDX-License-Identifier: Apache-2.0 -/
import NativeSettlement
import SoraSwap.BridgeClaims
import Iroha.Isi.Governance.SccpMessages

/-! Positive releases observed at successful SCCP submit or retry calls.
The record keeps the fee field even when reconciliation caps its credit.
Intervening reach preserves terminal records. It may change the ledger
and may include other releases, so a history need not be exhaustive. -/

namespace SoraSwap.NativeBridgePayout
open Iroha Iroha.Isi.Governance Iroha.Isi.Governance.Sccp
open NativeSettlement (Attempt WithinLimit)
open BridgeClaims (Payout)

variable {P : Type} {e : Env P} {w v u : World (State P)}
  {x : Payout} {xs : List Payout}

def project (i : Nat) (m : InRec) (q : Nat) : Payout :=
  ⟨i, m.network, m.revision, m.amount, m.sender, m.recipient, m.fee, q⟩

def record (x : Payout) : InRec :=
  ⟨x.network, x.revision, x.face, x.recipient, x.sender, x.fee, .released x.gross⟩

structure Release (e : Env P) (w : World (State P)) (x : Payout) (v : World (State P)) : Prop where
  attempt : Attempt e w x.burn v
  seen : v.fam.inbound x.burn = some (record x)
  positive : 0 < x.gross

theorem projected {i m q} (attempt : Attempt e w i v) (seen : v.fam.inbound i = some m)
    (status : m.status = .released q) (positive : 0 < q) : Release e w (project i m q) v := by
  refine ⟨attempt, ?_, positive⟩
  change v.fam.inbound i = _
  rw [seen]
  cases m
  simp only at status
  subst_vars
  rfl

theorem scaled (cs : List (AccountId × Nat)) :
    (cs.map fun c => c.2 * Sccp.unit).sum = (cs.map Prod.snd).sum * BridgeClaims.unit := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]
    rfl

/-- This uses the actual escrow and ordered kernel movements, in the asset
of the payout's network. The recipient and fee sink can coincide, and a leg
can be zero. -/
theorem Release.payment (h : Release e w x v) :
    let fee := min x.fee x.gross
    let sink := if fee = 0 then none else w.fam.feeSink
    ∃ t a reg,
      let cs := credits a (x.gross - fee) sink fee
      let created := if 0 < x.gross - fee ∧ reg = false then some a else none
      w.fam.routes.get x.network = some t ∧
      e.classify w.fam.pol w.ledger x.recipient = some (.creditable a reg) ∧
      (fee ≠ 0 → sink ≠ none) ∧
      (cs.map Prod.snd).sum = x.gross ∧
      (cs.map fun c => c.2 * Sccp.unit).sum = BridgeClaims.units x ∧
      PaidAll e w.authz x.network t.escrow cs w.fam.pol
        (withAccounts w.ledger (newAccount (.release created x.gross cs))) v.fam.pol v.ledger := by
  obtain ⟨t, a, reg, route, classified, sink, total, paid⟩ :=
    (h.attempt.released h.seen rfl h.positive).1
  refine ⟨t, a, reg, route, classified, sink, total, ?_, paid⟩
  rw [scaled]
  exact congrArg (· * BridgeClaims.unit) total

/-- Limits apply at the staged decision, after the submit or retry preparatory writes. -/
theorem Release.limits (h : Release e w x v) :
    ∃ s b created cs, Kept w.fam s ∧
      (settleInbound e x.burn).run {w with fam := s} = .ok (b, v) ∧
      decideInbound e s w.ledger x.burn = .release created x.gross cs ∧
      WithinLimit s x.burn (record x) x.gross :=
  (h.attempt.released h.seen rfl h.positive).2

theorem Release.custody (h : Release e w x v) :
    captured e w.ledger w.fam = true ∧ balanced e w.ledger w.fam v.ledger v.fam = true ∧
    v.ledger.supply = w.ledger.supply ∧ (Solvent e w → Solvent e v) := by
  have call := h.attempt
  generalize x.burn = i at call
  cases call with
  | submit run _ =>
    obtain ⟨before, _, after⟩ := (SubmitInbound.ok_iff ..).mp run
    exact ⟨before, after, SubmitInbound.conserved run, SubmitInbound.solvent run⟩
  | retry run =>
    obtain ⟨before, _, after⟩ := (Settle.ok_iff ..).mp run
    exact ⟨before, after, (Settle.within ..).supply_eq rfl rfl rfl run, guarded_solvent run⟩

theorem debitBacking {s : State P} {n r q : Nat} {t : Route} {z : Rev}
    (table : s.routes.get n = some t) (keyed : t.revs.Keyed)
    (slot : t.revs.get r = some z) (funds : q ≤ z.liability) :
    ∃ t', (debit s n r q).routes.get n = some t' ∧ t'.escrow = t.escrow ∧
      t'.revs.Keyed ∧ backing t' + q = backing t := by
  let z' := {z with liability := z.liability - q}
  refine ⟨{t with revs := t.revs.set r z'}, ?_, rfl, Table.keyed_set keyed r z', ?_⟩
  · simp [debit, setRev, table, slot, Table.get_set, z']
  have changeSum := Table.sum_set (fun _ x => x.liability) keyed r z'
  simp only [Table.at', slot, Option.map_some, Option.getD_some, z'] at changeSum
  simp only [backing, liabilities, z']
  omega

/-- The last claim can move residual backing from a revision to the stranded reserve. -/
theorem residualBacking {s : State P} {n r : Nat} {t : Route}
    (table : s.routes.get n = some t) (keyed : t.revs.Keyed) :
    ∃ t', (reserveResidual s n r).routes.get n = some t' ∧
      t'.escrow = t.escrow ∧ backing t' = backing t := by
  cases slot : t.revs.get r with
  | none => exact ⟨t, by simp [reserveResidual, rev, table, slot], rfl, rfl⟩
  | some z =>
    by_cases drain : (reconciled s n r && s.pendingIn (n,r) == 0 && s.pendingOut (n,r) == 0 &&
        s.pendingFace (n,r) == 0 && s.refunds (n,r) == 0) = true
    · by_cases zero : z.liability = 0
      · exact ⟨t, by simp [reserveResidual, rev, table, slot, drain, zero], rfl, rfl⟩
      let u := {t with stranded := t.stranded + z.liability}
      have read : (strand s n z.liability).routes.get n = some u := by
        simp [strand, table, Table.get_set, u]
      obtain ⟨t', get, owner, _, drop⟩ := debitBacking read keyed slot (Nat.le_refl _)
      refine ⟨t', ?_, owner, ?_⟩
      · simpa [reserveResidual, rev, table, slot, drain, zero] using get
      simp only [backing, liabilities, u] at drop ⊢
      omega
    · exact ⟨t, by simp only [reserveResidual, drain]; exact table, rfl, rfl⟩

theorem claimBacking {s : State P} {n r face : Nat} {t : Route}
    (table : s.routes.get n = some t) (keyed : t.revs.Keyed) :
    ∃ t', (claim s n r face).routes.get n = some t' ∧
      t'.escrow = t.escrow ∧ backing t' = backing t := by
  unfold claim
  split
  · split
    · rename_i c _ _
      let updated := {c with settled := c.settled + face}
      exact residualBacking (r := r) (s := {s with recon := put s.recon (n,r) (some updated)})
        table keyed
    · exact ⟨t, table, rfl, rfl⟩
  · exact ⟨t, table, rfl, rfl⟩

theorem balanceDebit {n q : Nat} {t t' : Route}
    (pre : captured e w.ledger w.fam = true)
    (guard : balanced e w.ledger w.fam v.ledger v.fam = true)
    (initial : w.fam.routes.get n = some t) (closing : v.fam.routes.get n = some t')
    (owner : t'.escrow = t.escrow) (drop : backing t' + q = backing t) :
    v.ledger.amount (escrowKey e n t) + q * Sccp.unit = w.ledger.amount (escrowKey e n t) := by
  simp only [balanced, captured, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at pre guard
  obtain ⟨u, old⟩ := Option.isSome_iff_exists.mp (pre _ (get_mem initial)).1
  obtain ⟨u', now⟩ := Option.isSome_iff_exists.mp (guard.1.1 _ (get_mem closing)).1
  have equation := (guard.2 _ (get_mem closing)).1
  simp only [initial, Option.bind_some, old, now, Option.map_some, Option.getD_some] at equation
  have diff : u' + q = u := by omega
  have ownerKey : escrowKey e n t' = escrowKey e n t := by simp only [escrowKey, owner]
  rw [← ownerKey, units_covered now, ownerKey, units_covered old, ← Nat.add_mul, diff]

theorem staging {i} (attempt : Attempt e w i v) :
    ∃ s b, s.routes = w.fam.routes ∧ Settled e i {w with fam := s} v b := by
  cases attempt with
  | @submit wire who n r bytes proof payload _ _ run decoded =>
    obtain ⟨_, ⟨_, p, b, read, done⟩, _⟩ := (SubmitInbound.ok_iff ..).mp run
    have same := Option.some.inj (read.symm.trans decoded)
    subst payload
    exact ⟨SubmitInbound.proven wire who n r proof p w.fam, b, rfl, done⟩
  | @retry wire who _ _ _ run =>
    refine ⟨Settle.charge wire who i w.fam, true, ?_, ((Settle.ok_iff ..).mp run).2.1⟩
    unfold Settle.charge
    split
    · split <;> rfl
    · rfl

theorem applied {i m q b} (done : Settled e i w v b)
    (seen : v.fam.inbound i = some m) (status : m.status = .released q) (positive : 0 < q) :
    ∃ prev created cs pol, w.fam.inbound i = some prev ∧
      m = {prev with status := .released q} ∧
      decideInbound e w.fam w.ledger i = .release created q cs ∧
      v.fam = inboundAfter e i prev (.release created q cs) {w.fam with pol := pol} := by
  have allowed := settled_not_refused done
  obtain ⟨prev, prior, _, ⟨pol, l, _, rfl⟩, _⟩ := done
  cases h : decideInbound e w.fam w.ledger i
  · exact absurd h (allowed _)
  all_goals simp only [h, inboundAfter, claim_inbound, setIn, put_same, Option.some.injEq] at seen
  all_goals subst m
  all_goals simp at status
  all_goals subst q
  · contradiction
  · exact ⟨prev, _, _, pol, prior, rfl, rfl, rfl⟩

theorem funded {s : State P} {l : Iroha.Ledger} {i m created q cs}
    (seen : s.inbound i = some m)
    (pay : decideInbound e s l i = .release created q cs) :
    ∃ z, rev s m.network m.revision = some z ∧ q ≤ z.liability ∧ q ≤ m.amount := by
  simp only [decideInbound, seen] at pay
  split at pay <;> try contradiction
  split at pay <;> try contradiction
  rename_i z _ revision
  split at pay <;> try contradiction
  split at pay <;> try contradiction
  rename_i reconciled
  split at pay <;> try contradiction
  split at pay <;> try contradiction
  rename_i enough
  split at pay <;> try contradiction
  split at pay <;> try contradiction
  · unfold decideRelease at pay
    dsimp only at pay
    split at pay <;> try contradiction
    split at pay <;> try contradiction
    split at pay <;> try contradiction
    cases pay
    refine ⟨z, revision, Nat.le_of_not_gt enough, ?_⟩
    unfold reconPayout at reconciled
    split at reconciled
    · cases reconciled
      exact Nat.le_refl _
    · rename_i b d _
      cases h : payout b d m.amount (z.liability - s.refunds (m.network,m.revision)) with
      | none => simp [h] at reconciled
      | some amount =>
        rw [h] at reconciled
        cases reconciled
        obtain ⟨hd, ratio, rfl, _⟩ := payout_exact h
        exact Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left m.amount ratio))
          (Nat.le_of_eq (Nat.mul_div_cancel _ hd))
  · unfold decideBounce at pay
    dsimp only at pay
    repeat' first | contradiction | split at pay

theorem Release.decision (h : Release e w x v) :
    ∃ (s : State P) (m : InRec) (z : Rev), s.routes = w.fam.routes ∧
      rev s x.network x.revision = some z ∧
      x.gross ≤ z.liability ∧ x.gross ≤ x.face ∧
      v.fam = claim (setIn (decPending (debit s x.network x.revision x.gross)
          x.network x.revision) x.burn m (.released x.gross)) x.network x.revision x.face := by
  obtain ⟨stage, b, routes, done⟩ := staging h.attempt
  obtain ⟨m, created, cs, pol, seen, same, pay, writes⟩ := applied done h.seen rfl h.positive
  obtain ⟨z, revision, enough, bound⟩ := funded seen pay
  have net : x.network = m.network := congrArg InRec.network same
  have ver : x.revision = m.revision := congrArg InRec.revision same
  have face : x.face = m.amount := congrArg InRec.amount same
  rw [net, ver, face]
  exact ⟨{stage with pol := pol}, m, z, routes, revision, enough, bound, writes⟩

theorem Release.face (h : Release e w x v) : x.gross ≤ x.face := by
  obtain ⟨_, _, _, _, _, _, bound, _⟩ := h.decision
  exact bound

/-- The native route's escrow loses exactly the ledger-scaled gross payout,
in the asset of the payout's network.
The revision table must have unique keys, since a map update removes every
entry at that key. No claim about the receiving account's balance is needed. -/
theorem Release.debit {t : Route} (h : Release e w x v)
    (initial : w.fam.routes.get x.network = some t) (keyed : t.revs.Keyed) :
    (∃ t', v.fam.routes.get x.network = some t' ∧ t'.escrow = t.escrow ∧
      backing t' + x.gross = backing t) ∧
    v.ledger.amount (escrowKey e x.network t) + BridgeClaims.units x =
      w.ledger.amount (escrowKey e x.network t) := by
  obtain ⟨s, m, z, routes, revision, enough, _, writes⟩ := h.decision
  have table : s.routes.get x.network = some t := routes ▸ initial
  simp only [rev, table, Option.bind_some] at revision
  obtain ⟨paid, get, owner, stillKeyed, drop⟩ := debitBacking table keyed revision enough
  let closing := setIn (decPending (Sccp.debit s x.network x.revision x.gross)
    x.network x.revision) x.burn m (.released x.gross)
  obtain ⟨final, read, same, equal⟩ :=
    claimBacking (s := closing) (r := x.revision) (face := x.face) get stillKeyed
  have after : v.fam.routes.get x.network = some final := by rw [writes]; exact read
  have preserved := same.trans owner
  have debit : backing final + x.gross = backing t := by rw [equal, drop]
  exact ⟨⟨final, after, preserved, debit⟩,
    balanceDebit h.custody.1 h.custody.2.1 initial after preserved debit⟩

theorem Release.moves (h : Release e w x v) : Moves e w v := by
  have call := h.attempt
  generalize x.burn = i at call
  cases call with
  | submit run _ => exact .inbound run
  | retry run => exact .settle run

theorem Release.later (h : Release e w x v) (gap : Reach e v u) :
    u.fam.inbound x.burn = some (record x) :=
  (reach_kept gap).inbound _ _ h.seen rfl

theorem Release.noReplay (h : Release e w x v) (gap : Reach e v u) {z} :
    ¬ Attempt e u x.burn z := by
  intro retry
  exact Bool.false_ne_true (retry.fresh (h.later gap))

inductive History (e : Env P) : World (State P) → List Payout → World (State P) → Prop where
  | nil {w v : World (State P)} (gap : Reach e w v) : History e w [] v
  | cons {w s t v : World (State P)} {x : Payout} {xs : List Payout} (gap : Reach e w s) (pay : Release e s x t) (tail : History e t xs v) :
      History e w (x :: xs) v

theorem join (first : Reach e w v) (second : Reach e v u) : Reach e w u := by
  induction second with
  | start => exact first
  | step _ move ih => exact .step ih move

theorem History.reach (h : History e w xs v) : Reach e w v := by
  induction h with
  | nil gap => exact gap
  | cons gap pay _ ih => exact join (.step gap pay.moves) ih

theorem History.witness (h : History e w xs v) (mem : x ∈ xs) :
    ∃ s t, Reach e w s ∧ Release e s x t ∧ Reach e t v := by
  induction h with
  | nil => contradiction
  | cons gap pay tail ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨_, _, gap, pay, tail.reach⟩
    obtain ⟨s, t, pre, call, post⟩ := ih rest
    exact ⟨s, t, join (.step gap pay.moves) pre, call, post⟩

theorem History.terminal (h : History e w xs v) (mem : x ∈ xs) :
    v.fam.inbound x.burn = some (record x) := by
  obtain ⟨_, _, _, call, post⟩ := h.witness mem
  exact call.later post

theorem History.noReplay (h : History e w xs v) (mem : x ∈ xs) (gap : Reach e v u) {z} :
    ¬ Attempt e u x.burn z := by
  obtain ⟨_, _, _, call, post⟩ := h.witness mem
  exact call.noReplay (join post gap)

theorem History.unique (h : History e w xs v) : (xs.map Payout.burn).Nodup := by
  induction h with
  | nil => exact .nil
  | cons _ pay tail ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro again
    obtain ⟨y, mem, same⟩ := List.mem_map.mp again
    obtain ⟨_, _, pre, call, _⟩ := tail.witness mem
    exact pay.noReplay pre (same ▸ call.attempt)

end SoraSwap.NativeBridgePayout

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeBridgePayout.projected, `SoraSwap.NativeBridgePayout.scaled,
      `SoraSwap.NativeBridgePayout.Release.payment, `SoraSwap.NativeBridgePayout.Release.limits,
      `SoraSwap.NativeBridgePayout.Release.custody, `SoraSwap.NativeBridgePayout.Release.moves,
      `SoraSwap.NativeBridgePayout.Release.later, `SoraSwap.NativeBridgePayout.Release.noReplay,
      `SoraSwap.NativeBridgePayout.debitBacking,
      `SoraSwap.NativeBridgePayout.residualBacking,
      `SoraSwap.NativeBridgePayout.claimBacking,
      `SoraSwap.NativeBridgePayout.balanceDebit,
      `SoraSwap.NativeBridgePayout.staging,
      `SoraSwap.NativeBridgePayout.applied,
      `SoraSwap.NativeBridgePayout.funded,
      `SoraSwap.NativeBridgePayout.Release.decision,
      `SoraSwap.NativeBridgePayout.Release.face,
      `SoraSwap.NativeBridgePayout.Release.debit,
      `SoraSwap.NativeBridgePayout.join, `SoraSwap.NativeBridgePayout.History.reach,
      `SoraSwap.NativeBridgePayout.History.witness, `SoraSwap.NativeBridgePayout.History.terminal,
      `SoraSwap.NativeBridgePayout.History.noReplay, `SoraSwap.NativeBridgePayout.History.unique] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked native SCCP payout projection and replay protection"
