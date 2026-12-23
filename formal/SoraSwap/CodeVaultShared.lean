/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeVaultCommit
import SoraSwap.CodeVaultDirectory

/-!
Global lookup for compiled calls. Deposits and burns name a vault.
Claims instead recover it from the stored request. With no request,
the fallback is immaterial because the lookup aborts before payment.
-/
namespace SoraSwap.CodeVaultShared
open CodeVaultDirectory (Directory binding project routes install Respects Valid)
open CodeVaultIndex (Book)
open CodeVaultSelect (Accurate Encoding)
open CodePolicy (Loaded)
open Vault (Config Event)
open VaultExecution (Call)

variable {n m v : Nat}

def target (d : Directory n m v) (k : Fin v) : Call m → Fin v
  | .claim id => (binding d id).getD k
  | _ => k

def view (d : Directory n m v) (k : Fin v) : Book n m :=
  ⟨{project d k with request := fun i => (d.rows i).map Prod.snd, status := d.status},d.index⟩

def execute (g : CodeImage.File) (z : Encoding) (cfg : Fin v → Config n) (auth : Ledger.Admit n)
    (d : Directory n m v) (k : Fin v) (a : Fin n) (op : Call m) :
    Option (Event n m × Directory n m v) := do
  let j := target d k op
  let (ev,t) ← CodeVaultCommit.execute g z (cfg j) auth (view d j) a op
  return (ev,{install d j ev t.state with index := t.index})

def commit (g : CodeImage.File) (z : Encoding) (cfg : Fin v → Config n) (auth : Ledger.Admit n)
    (d : Directory n m v) (k : Fin v) (a : Fin n) (op : Call m) :=
  ((execute g z cfg auth d k a op).map Prod.snd).getD d

variable {g : Loaded} {z : Encoding} {cfg : Fin v → Config n} {auth : Ledger.Admit n}
  {d f : Directory n m v} {k j : Fin v} {a : Fin n} {op : Call m} {e : Event n m}

theorem correct (ok : CodeVaultImage.Checked g)
    (layout : Accurate z (cfg (target d k op)) (project d (target d k op))) :
    execute g.file z cfg auth d k a op =
      CodeVaultDirectory.execute cfg auth d (target d k op) a op := by
  have aligned : Accurate z (cfg (target d k op)) (view d (target d k op)).state :=
    ⟨layout.fallback,layout.asyncFlag,layout.slots⟩
  unfold execute
  dsimp only
  rw [CodeVaultCommit.posted ok aligned,CodeVaultIndex.execute]
  have reject : (failure : Option Unit) = none := rfl
  cases op with
  | deposit q =>
    simp [CodeVaultDirectory.execute,routes,target,VaultExecution.Projection.execute,view,project,
      install,guard,CodeVaultIndex.update]
    simp only [Option.map_eq_bind,Option.bind_assoc,Function.comp_apply,Option.bind_some]
  | request id q =>
    cases row : d.rows id with
    | none =>
      simp [CodeVaultDirectory.execute,routes,target,VaultExecution.Projection.execute,view,project,
        install,guard,binding,row,CodeVaultIndex.update]
      simp only [Option.map_eq_bind,Option.bind_assoc,Function.comp_apply,Option.bind_some]
    | some r =>
      simp [CodeVaultDirectory.execute,routes,target,VaultExecution.Projection.execute,view,
        guard,row,reject]
  | claim id =>
    cases row : d.rows id with
    | none =>
      simp [CodeVaultDirectory.execute,routes,target,VaultExecution.Projection.execute,view,
        guard,binding,row,reject]
    | some r =>
      simp [CodeVaultDirectory.execute,routes,target,VaultExecution.Projection.execute,view,project,
        install,guard,binding,row,CodeVaultIndex.update]
      simp only [Option.map_eq_bind,Option.bind_assoc,Function.comp_apply,Option.bind_some]

theorem committed (ok : CodeVaultImage.Checked g)
    (layout : Accurate z (cfg (target d k op)) (project d (target d k op))) :
    commit g.file z cfg auth d k a op =
      CodeVaultDirectory.commit cfg auth d (target d k op) a op := by
  rw [commit,correct ok layout,CodeVaultDirectory.commit]

theorem effects (ok : CodeVaultImage.Checked g)
    (layout : Accurate z (cfg (target d k op)) (project d (target d k op)))
    (success : execute g.file z cfg auth d k a op = some (e,f)) :
    let selected := target d k op
    Vault.Step (cfg selected) auth (project d selected) e (project f selected) ∧
    f.index = CodeVaultIndex.update d.index e ∧ f.slot = d.slot ∧
    ∀ l, l ≠ selected → project f l = {project d l with ledger := f.ledger} := by
  rw [correct ok layout] at success
  exact CodeVaultDirectory.effects success

theorem invariant (ok : CodeVaultImage.Checked g)
    (layout : Accurate z (cfg (target d k op)) (project d (target d k op)))
    (index : Valid d) (valid : ∀ i, VaultRelease.Valid (cfg i) (project d i))
    (safe : ∀ l, l ≠ target d k op → Respects (cfg (target d k op)) (cfg l) a op) :
    let out := commit g.file z cfg auth d k a op
    Valid out ∧ ∀ i, VaultRelease.Valid (cfg i) (project out i) := by
  rw [committed ok layout]
  exact ⟨CodeVaultDirectory.valid_commit index _ _ _ _ _,CodeVaultDirectory.accounted valid safe _⟩

theorem later {u : Directory n m v} (ok : CodeVaultImage.Checked g)
    (prior : CodeVaultDirectory.Later cfg u d)
    (layout : Accurate z (cfg (target d k op)) (project d (target d k op))) :
    CodeVaultDirectory.Later cfg u (commit g.file z cfg auth d k a op) := by
  rw [committed ok layout]
  exact prior.call _ _ _ _

theorem finality {u : Directory n m v} {id : Fin m} {q : Nat} {claim burn : Encoding}
    (ok : CodeVaultImage.Checked g) (index : Valid d)
    (first : Accurate z (cfg (target d k (.claim id))) (project d (target d k (.claim id))))
    (paid : execute g.file z cfg auth d k a (.claim id) = some (e,f))
    (prior : CodeVaultDirectory.Later cfg f u)
    (again : Accurate claim (cfg (target u j (.claim id))) (project u (target u j (.claim id))))
    (reuse : Accurate burn (cfg j) (project u j)) (grant : Ledger.Admit n) (actor : Fin n) :
    execute g.file claim cfg grant u j actor (.claim id) = none ∧
    execute g.file burn cfg grant u j actor (.request id q) = none := by
  rw [correct ok first] at paid
  rw [correct ok again,correct ok (d := u) (k := j) (op := .request id q) reuse]
  exact ⟨(CodeVaultDirectory.finality index paid prior grant _ actor q).1,
    (CodeVaultDirectory.finality index paid prior grant j actor q).2⟩

end SoraSwap.CodeVaultShared
