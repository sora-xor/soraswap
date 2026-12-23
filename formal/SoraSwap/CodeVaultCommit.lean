/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeVaultBatch

/-!
Atomic admission of the compiled effects. Compare optional event and
entire post-state, including the directory, even on failed admission.
-/
namespace SoraSwap.CodeVaultCommit
open CodeVaultBatch (preview expected exact_proposal ops proposed)
open CodeVaultPost (settle deposit request claim)
open CodeVaultSelect (Encoding Accurate)
open CodeVaultIndex (Book)
open VaultExecution (Call)
open Vault (Config Event)
open CodePolicy (Loaded)

variable {n m : Nat}

def execute (f : CodeImage.File) (z : Encoding) (c : Config n) (auth : Ledger.Admit n)
    (b : Book n m) (a : Fin n) (call : Call m) :=
  (preview f z c b a call).bind (settle auth b)

def commit (f : CodeImage.File) (z : Encoding) (c : Config n) (auth : Ledger.Admit n)
    (b : Book n m) (a : Fin n) (call : Call m) :=
  ((execute f z c auth b a call).map Prod.snd).getD b

variable {x : Loaded} {z : Encoding} {c : Config n} {auth : Ledger.Admit n}
  {b d : Book n m} {a : Fin n} {op : Call m} {e : Event n m}

theorem posted (ok : CodeVaultImage.Checked x) (layout : Accurate z c b.state) :
    execute x.file z c auth b a op = CodeVaultIndex.execute c auth b a op := by
  have fail : (failure : Option Unit) = none := rfl
  rw [execute,exact_proposal ok layout,CodeVaultIndex.execute]
  cases op with
  | deposit q =>
    by_cases valid : q > 0 ∧ a ≠ c.custody
    · cases paid : Ledger.step auth b.state.ledger ⟨c.underlying,.transfer a c.custody q⟩ with
      | none => simp [expected,VaultExecution.Projection.execute,valid,guard,settle,deposit,Ledger.run,paid]
      | some mid =>
        cases mint : Ledger.step auth mid ⟨c.share,.mint a q⟩ <;>
          simp [expected,VaultExecution.Projection.execute,valid,guard,settle,deposit,Ledger.run,paid,mint,
            CodeVaultIndex.update]
    · simp [expected,VaultExecution.Projection.execute,valid,guard,fail]
  | request id q =>
    cases found : b.state.request id with
    | some r => simp [expected,VaultExecution.Projection.execute,found,guard,fail]
    | none =>
      by_cases valid : q > 0 ∧ b.state.shares ≥ q ∧ q / Vault.quantum c * Vault.quantum c = q
      · cases burned : Ledger.step auth b.state.ledger ⟨c.share,.burn a q⟩ <;>
          simp [expected,VaultExecution.Projection.execute,valid,found,guard,settle,request,Ledger.run,
            burned,CodeVaultIndex.update]
      · simp [expected,VaultExecution.Projection.execute,valid,found,guard,fail]
  | claim id =>
    cases found : b.state.request id with
    | none => simp [expected,VaultExecution.Projection.execute,found]
    | some r =>
      by_cases valid : r.owner = a ∧ (b.state.status id = .waiting ∨ b.state.status id = .ready) ∧
          (b.state.status id = .waiting → b.state.slot ≥ r.due)
      · have due := fun h => valid.2.2 h
        cases paid : Ledger.step auth b.state.ledger ⟨c.underlying,.transfer c.custody a r.amount⟩ <;>
          simp [expected,VaultExecution.Projection.execute,valid,found,guard,settle,claim,Ledger.run,
            paid,CodeVaultIndex.update] <;> split <;> first | contradiction | simp_all [settle,Ledger.run]
      · simp [expected,VaultExecution.Projection.execute,valid,found,guard,fail]

theorem committed (ok : CodeVaultImage.Checked x) (layout : Accurate z c b.state) :
    commit x.file z c auth b a op = CodeVaultIndex.commit c auth b a op := by
  rw [commit,posted ok layout,CodeVaultIndex.commit]

theorem correspondence (ok : CodeVaultImage.Checked x) (layout : Accurate z c b.state) :
    execute x.file z c auth b a op = some (e,d) ↔
      VaultExecution.Records a op e ∧ Vault.Step c auth b.state e d.state ∧
        d.index = CodeVaultIndex.update b.index e := by
  rw [posted ok layout,CodeVaultIndex.correspondence]

theorem success (ok : CodeVaultImage.Checked x) (layout : Accurate z c b.state)
    (run : execute x.file z c auth b a op = some (e,d)) :
    ops (preview x.file z c b a op) = VaultJournal.postings c e ∧
    Ledger.run auth b.state.ledger (ops (preview x.file z c b a op)) = some d.state.ledger := by
  rw [posted ok layout,CodeVaultIndex.projection] at run
  rw [proposed ok layout]
  exact VaultJournal.success run.1

theorem rejected (ok : CodeVaultImage.Checked x) (layout : Accurate z c b.state)
    (fail : execute x.file z c auth b a op = none) :
    commit x.file z c auth b a op = b ∧
    (ops (preview x.file z c b a op) = [] ∨
      Ledger.run auth b.state.ledger (ops (preview x.file z c b a op)) = none) ∧
    ∀ ev out, VaultExecution.Records a op ev → ¬ Vault.Step c auth b.state ev out := by
  rw [posted ok layout] at fail
  rw [committed ok layout,proposed ok layout]
  obtain ⟨same,never⟩ := CodeVaultIndex.rejected fail
  simp [CodeVaultIndex.execute] at fail
  exact ⟨same,VaultJournal.failure fail,never⟩

end SoraSwap.CodeVaultCommit
