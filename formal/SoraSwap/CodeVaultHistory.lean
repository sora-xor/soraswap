/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeVaultCommit
import SoraSwap.CodeVaultLifecycle

/-! Arbitrary interleavings of admitted image calls, refused attempts,
bounded trigger passes, elapsed blocks, delay changes and share transfers. -/
namespace SoraSwap.CodeVaultHistory
open CodePolicy (Loaded)
open CodeVaultSelect (Encoding Accurate)
open CodeVaultCommit (execute commit posted committed correspondence)
open CodeVaultIndex (Book Later)
open CodeVaultLifecycle (Schedule tick)
open Vault (Config Event Step)
open VaultExecution (Call)

variable {n m : Nat}

inductive Outside : Event n m → Prop where
  | advance (slot) : Outside (.advance slot)
  | delay (a q) : Outside (.setDelay a q)
  | move (a b q) : Outside (.transferShares a b q)

inductive History (x : Loaded) (c : Config n) : Book n m → Book n m → Prop where
  | start (b) : History x c b b
  | attempt {b d} {z : Encoding} (prior : History x c b d) (layout : Accurate z c d.state)
      (auth : Ledger.Admit n) (a : Fin n) (op : Call m) :
      History x c b (commit x.file z c auth d a op)
  | scan {b d} (prior : History x c b d) (schedule : Schedule) :
      History x c b (tick d schedule).1
  | outside {b d s e auth} (prior : History x c b d) (allowed : Outside e)
      (step : Step c auth d.state e s) : History x c b ⟨s,d.index⟩

variable {x : Loaded} {c : Config n} {auth : Ledger.Admit n} {a : Fin n}
  {z y : Encoding} {b d f : Book n m} {id : Fin m} {q : Nat} {e : Event n m}

theorem History.later (run : History x c b d) (ok : CodeVaultImage.Checked x) : Later c b d := by
  induction run with
  | start => exact .refl _
  | attempt _ layout auth actor op prior =>
    rw [committed ok layout]
    exact prior.call auth actor op
  | scan _ schedule prior => exact CodeVaultLifecycle.later prior schedule
  | outside _ allowed step prior =>
    exact prior.next step (by cases allowed <;> rfl)

theorem invariant (ok : CodeVaultImage.Checked x) (run : History x c b d)
    (dense : CodeVaultIndex.Valid b.index b.state) (valid : VaultRelease.Valid c b.state) :
    CodeVaultIndex.Valid d.index d.state ∧ VaultRelease.Valid c d.state :=
  (run.later ok).sound dense valid

theorem funded (ok : CodeVaultImage.Checked x) (layout : Accurate z c b.state)
    (paid : execute x.file z c auth b a (.deposit q) = some (e,d)) :
    0 < q ∧ a ≠ c.custody ∧
    d.state.ledger.balance c.underlying a + q = b.state.ledger.balance c.underlying a ∧
    d.state.ledger.balance c.underlying c.custody = b.state.ledger.balance c.underlying c.custody + q ∧
    d.state.ledger.balance c.share a = b.state.ledger.balance c.share a + q ∧
    d.state.assets = b.state.assets + q ∧ d.state.shares = b.state.shares + q ∧
    d.state.pending = b.state.pending ∧ d.index = b.index := by
  obtain ⟨record,step,idx⟩ := (correspondence ok layout).mp paid
  cases record
  obtain ⟨pos,diff,debit,credit,mint,assets,shares,pending⟩ := Vault.deposit_exact step
  exact ⟨pos,diff,debit,credit,mint,assets,shares,pending,idx⟩

theorem fixed (ok : CodeVaultImage.Checked x) (layout : Accurate z c b.state)
    (dense : CodeVaultIndex.Valid b.index b.state) (valid : VaultRelease.Valid c b.state)
    (burned : execute x.file z c auth b a (.request id q) = some (e,d))
    (later : History x c d f) :
    b.index.byIndex b.index.next = none ∧ f.index.byIndex b.index.next = some id ∧
    f.state.request id = some ⟨a,q,b.state.slot+b.state.delay⟩ ∧
    d.state.ledger.balance c.share a + q = b.state.ledger.balance c.share a ∧
    d.state.pending = b.state.pending + q := by
  rw [posted ok layout] at burned
  obtain ⟨_,empty,_,row,_,found,_,debit,pending⟩ :=
    CodeVaultIndex.appended dense valid.sound burned
  obtain ⟨_,step,index⟩ := CodeVaultIndex.correspondence.mp burned
  have dense' := CodeVaultIndex.preserves dense step
  rw [← index] at dense'
  obtain ⟨held,saved,_⟩ := (later.later ok).saved dense' row
  exact ⟨empty,held,saved.trans found,debit,pending⟩

theorem available (ok : CodeVaultImage.Checked x) (layout : Accurate z c b.state) :
    (∃ ev out, execute x.file z c auth b a (.claim id) = some (ev,out)) ↔
      ∃ ev out, VaultExecution.Projection.execute c auth b.state a (.claim id) = some (ev,out) := by
  simp only [posted ok layout,CodeVaultIndex.projection]
  constructor
  · rintro ⟨ev,out,run,_⟩
    exact ⟨ev,out.state,run⟩
  · rintro ⟨ev,out,run⟩
    exact ⟨ev,⟨out,CodeVaultIndex.update b.index ev⟩,run,rfl⟩

theorem terms {owner : Fin n} {grant : Ledger.Admit n}
    (ok : CodeVaultImage.Checked x) (layout : Accurate z c b.state)
    (valid : VaultRelease.Valid c b.state)
    (opened : execute x.file z c auth b owner (.request id q) = some (e,d))
    (later : History x c d f) (encoding : Accurate y c f.state) :
    (∃ ev out, execute x.file y c grant f a (.claim id) = some (ev,out)) ↔
      owner = a ∧ f.state.status id ≠ .paid ∧ b.state.slot + b.state.delay ≤ f.state.slot ∧
      grant f.state.ledger ⟨c.underlying,.transfer c.custody owner q⟩ = true := by
  rw [posted ok layout,CodeVaultIndex.projection] at opened
  rw [available ok encoding]
  exact VaultRelease.original_iff valid opened.1 (later.later ok).accounted

theorem once (ok : CodeVaultImage.Checked x) (layout : Accurate z c b.state)
    (valid : VaultRelease.Valid c b.state)
    (paid : execute x.file z c auth b a (.claim id) = some (e,d))
    (later : History x c d f) (encoding : Accurate y c f.state)
    (grant : Ledger.Admit n) (actor : Fin n) :
    execute x.file y c grant f actor (.claim id) = none ∧
    commit x.file y c grant f actor (.claim id) = f := by
  rw [posted ok layout] at paid
  rw [posted ok encoding,committed ok encoding]
  exact CodeVaultIndex.no_replay valid paid (later.later ok) grant actor

end SoraSwap.CodeVaultHistory
