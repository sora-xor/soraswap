/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeReconciliation
import SoraSwap.CodeBridgeApproval

/-!
Compare a positive native payout with the local compiled transition.
A governed association of the native burn ID to the local message, and
the authenticity and units of the native payout, remain assumptions.
This is an evidence check. It does not change either payer's behavior.
-/
namespace SoraSwap.CodeBridgeReconcile
open CodeBridgeSelect (Encoding)
open CodeBridgeCommit (execute preview)
open CodePolicy (Loaded)
open Settlement (State Call Registry Controls)
open BridgeReconciliation (check)
open Ledger (Admit Asset)

variable {n : Nat}

structure Credit where
  message : Nat
  coin : Asset
  units : Nat

def reconcile (file : CodeImage.File) (z : Encoding) (c : Registry n) (p : Controls n)
    (auth : Admit n) (s : State n) (e : Call n) (credit : Credit) : Bool :=
  let k := c.key e.route
  e.id == credit.message && c.asset k == credit.coin && c.homeDomain k == 0 &&
    match execute file z c p auth s e, preview file z c p s e with
    | some t,some plan => check c s t e credit.units plan.op
    | _,_ => false

variable {g : Loaded} {z : Encoding} {c : Registry n} {p : Controls n}
  {s t : State n} {e : Call n} {auth : Admit n} {credit : Credit}

theorem accepted (ok : CodeBridgeImage.Checked g) :
    reconcile g.file z c p auth s e credit = true ↔
      e.id = credit.message ∧ c.asset (c.key e.route) = credit.coin ∧
      c.homeDomain (c.key e.route) = 0 ∧
      ∃ t, execute g.file z c p auth s e = some t ∧
        check c s t e credit.units (Settlement.operation c e) = true := by
  unfold reconcile
  cases hit : execute g.file z c p auth s e with
  | none => simp
  | some t =>
    obtain ⟨_,pre,_⟩ := CodeBridgeCommit.applied ok hit
    simp [pre,CodeBridgePlan.proposal,and_assoc]

theorem exact (ok : CodeBridgeImage.Checked g) {caller recipient : Fin n}
    (incoming : e.direction = .receive caller recipient) :
    reconcile g.file z c p auth s e credit = true ↔
      e.id = credit.message ∧ c.asset (c.key e.route) = credit.coin ∧
      c.homeDomain (c.key e.route) = 0 ∧
      (∃ t, execute g.file z c p auth s e = some t) ∧
      recipient = c.vault (c.key e.route) ∧ e.amount = credit.units := by
  rw [accepted ok]
  constructor
  · rintro ⟨msg,coin,home,t,paid,pass⟩
    exact ⟨msg,coin,home,⟨t,paid⟩,(BridgeReconciliation.exact_amount
      ((CodeBridgeCommit.posted ok).symm.trans paid) incoming home _).mp pass⟩
  · rintro ⟨msg,coin,home,⟨t,paid⟩,same⟩
    exact ⟨msg,coin,home,t,paid,(BridgeReconciliation.exact_amount
      ((CodeBridgeCommit.posted ok).symm.trans paid) incoming home _).mpr same⟩

theorem retired (ok : CodeBridgeImage.Checked g)
    (pass : reconcile g.file z c p auth s e credit = true) :
    ∃ t, execute g.file z c p auth s e = some t ∧
      t.ledger = s.ledger ∧ t.consumed credit.message = true ∧
      t.locked (c.key e.route) + credit.units = s.locked (c.key e.route) := by
  obtain ⟨msg,_,home,t,paid,guarded⟩ := (accepted ok).mp pass
  refine ⟨t,paid,?_⟩
  rw [← msg]
  cases dir : e.direction with
  | send => simp [check,Settlement.Call.outgoing,dir] at guarded
  | receive =>
    exact BridgeReconciliation.retired ((CodeBridgeCommit.posted ok).symm.trans paid)
      dir home guarded

theorem noPaidRow (ok : CodeBridgeImage.Checked g) {d : PostedHistory.Policy n}
    {m : BridgePosted.Manager n} {a : AssetPermit.Approval n} {actor : Fin n}
    {r : BridgePosted.Route} {x : MultiSigner.Call n} {before after : BridgePosted.State n}
    (app : BridgePosted.Applied d m before x after a r actor (.relay e)) :
    reconcile g.file z m.registry m.controls x.inv.auth before.cash e credit = false := by
  obtain ⟨_,_,_,⟨op,plan,_⟩,_⟩ := app.routed
  apply Bool.eq_false_iff.mpr
  intro h
  have pass := (accepted ok).mp h
  obtain ⟨_,_,_,_,_,guarded⟩ := pass
  simp [check,plan] at guarded

end SoraSwap.CodeBridgeReconcile
