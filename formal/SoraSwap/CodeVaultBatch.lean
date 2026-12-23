/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeVaultPost

/-! Exact proposals, including rejected calls, before ledger admission. -/
namespace SoraSwap.CodeVaultBatch
open CodeVaultPost (Proposal stage deposit request claim credited registered released rejected)
open CodeVaultMachine (interpret)
open CodeVaultSelect (Encoding Accurate select)
open CodeVaultIndex (Book)
open CodeVaultSpec (spec)
open CodePolicy (Loaded)
open VaultExecution (Call)
open Vault (Config quantum)

variable {n m : Nat}

def preview (f : CodeImage.File) (z : Encoding) (c : Config n) (b : Book n m) (a : Fin n)
    (call : Call m) :=
  (interpret f (select z c b.state a call)).bind (stage c b a call)

def expected (c : Config n) (b : Book n m) (a : Fin n) : Call m → Option (Proposal n m)
  | .deposit q =>
    if q > 0 ∧ a ≠ c.custody then some (deposit c b a q) else none
  | .request id q =>
    if (b.state.request id).isNone ∧ q > 0 ∧ b.state.shares ≥ q ∧ q / quantum c * quantum c = q
    then some (request c b a id q b.state.delay) else none
  | .claim id => do
    let r ← b.state.request id
    if r.owner = a ∧ (b.state.status id = .waiting ∨ b.state.status id = .ready) ∧
        (b.state.status id = .waiting → b.state.slot ≥ r.due)
    then some (claim c b a id r.amount) else none

variable {x : Loaded} {z : Encoding} {c : Config n} {b : Book n m} {a : Fin n}
  {op : Call m}

theorem exact_proposal (ok : CodeVaultImage.Checked x) (layout : Accurate z c b.state) :
    preview x.file z c b a op = expected c b a op := by
  rw [preview,CodeVaultTrace.image ok,Option.bind_some]
  cases op with
  | deposit q =>
    simp only [select,CodeVaultSelect.deposit,expected]
    split
    · rename_i zero
      rw [ite_eq_right (by omega)]
      exact rejected _ _ _ _ _ (by decide)
    split
    · rename_i same
      rw [ite_eq_right (by simp [same])]
      exact rejected _ _ _ _ _ (by decide)
    rw [ite_eq_left (by constructor <;> first | omega | assumption)]
    exact credited _ _ _ _
  | request id q =>
    simp only [select,CodeVaultSelect.request,expected]
    cases found : b.state.request id with
    | some r =>
      simp only [Option.isSome_some,↓reduceIte,Option.isNone_some,Bool.false_eq_true,false_and]
      exact rejected _ _ _ _ _ (by decide)
    | none =>
      simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,Option.isNone_none,true_and]
      split
      · rw [ite_eq_right (by omega)]
        exact rejected _ _ _ _ _ (by decide)
      split
      · rw [ite_eq_right (by omega)]
        exact rejected _ _ _ _ _ (by decide)
      split
      · rw [ite_eq_left (by omega),registered,layout.slots]
      · rw [ite_eq_right (by omega)]
        apply rejected
        simp [spec,CodeVaultSpec.abort]
  | claim id =>
    simp only [select,CodeVaultSelect.claim,expected]
    cases found : b.state.request id with
    | none => rfl
    | some r =>
      simp only [CodeVaultSelect.checked,bind,Option.bind]
      split
      · rename_i different
        rw [ite_eq_right (by simp [different])]
        exact rejected _ _ _ _ _ (by decide)
      rename_i same
      have eq : r.owner = a := by exact Classical.byContradiction same
      cases st : b.state.status id with
      | paid =>
        simp only [eq,reduceCtorEq,or_self,and_false,false_and,↓reduceIte]
        exact rejected _ _ _ _ _ (by decide)
      | ready =>
        simp only [eq,or_true,true_and,reduceCtorEq,false_implies,↓reduceIte]
        exact released _ _ _ _ true found
      | waiting =>
        simp only [eq,true_or,true_and,true_implies,ge_iff_le]
        split
        · rw [ite_eq_right (by omega)]
          exact rejected _ _ _ _ _ (by decide)
        · rw [ite_eq_left (by omega)]
          exact released _ _ _ _ false found

def ops (p : Option (Proposal n m)) := (p.map Proposal.ops).getD []

theorem proposed (ok : CodeVaultImage.Checked x) (layout : Accurate z c b.state) :
    ops (preview x.file z c b a op) = VaultJournal.queue c b.state a op := by
  rw [exact_proposal ok layout]
  cases op with
  | deposit q =>
    simp only [expected,VaultJournal.queue]
    split <;> rfl
  | request id q =>
    simp only [expected,VaultJournal.queue,VaultExecution.precision]
    split <;> rfl
  | claim id =>
    simp only [expected,VaultJournal.queue]
    cases found : b.state.request id with
    | none => rfl
    | some r =>
      cases st : b.state.status id <;> simp [ops,claim] <;> split <;> simp_all

end SoraSwap.CodeVaultBatch
