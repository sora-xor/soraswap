/- SPDX-License-Identifier: Apache-2.0 -/
import NativeEscrowAccess
import NativeBranchAccessExample

/-! Compare the same funding call before and after listing either
account. The restricted statement test uses a synthetic signed ticket.
It checks the release gate separately from execution acceptance. -/
namespace SoraSwap.NativeEscrowExample
open NativeEscrowChain (routes allowed inserted rollback)
open NativeEscrowAccess (restrict)
open NativeProgram (Call Store perform)
open NativeFunding (payer vault)
open NativePolicyExample (opening pay)
open NativeProgramExample (issue destroy)
open NativeRestart (schedule)
open NativeBranchAccessExample (totals attempts sequence)
open NativeStatementExample (ticket)
open NativeStatementTicket (spent)
open StatementAuthorityExamples (word)
open NativeBranchAccess (replies)
open SourceStatement (Statement)
open AssetAccess (Entry)
open AssetPath (Rule)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def listed (w : Store) (account : Iroha.AccountId) : Store :=
  {w with numeric.fam.custody.sccpRoutes := [account]}

theorem checks :
    allowed (routes opening) pay = true ∧
    allowed (routes (listed opening payer.account)) pay = false ∧
    allowed (routes (listed opening vault.account)) pay = false ∧
    allowed (routes (listed opening payer.account)) issue = false ∧
    allowed (routes (listed opening vault.account)) destroy = false := by
  decide +kernel

/-- In this particular payment fixture the route exclusions lead to
policy failure. The general result allows other prior failures. -/
theorem rejected :
    perform (listed opening payer.account) pay = .error .policy ∧
    perform (listed opening vault.account) pay = .error .policy :=
  ⟨rfl,rfl⟩

theorem atomic :
    let w := listed NativeProgramExample.opening vault.account
    let tx := NativeProgramExample.calls 1
    ∃ err, schedule w [tx] = ([⟨some err,[]⟩],w) := by
  intro w tx
  exact rollback (w := w) (cs := tx) (by decide +kernel) []

theorem hidden (read : NativeStatementTicket.Ticket → Option Statement) :
    replies totals [ticket] [] attempts (restrict opening read) = [none,none,read ticket,none] ∧
    replies totals [ticket] [] attempts (restrict (listed opening payer.account) read) =
      [none,none,none,none] ∧ spent totals [ticket] [] attempts = [word 4] := by
  rw [(sequence _).1,(sequence _).1]
  exact ⟨rfl,rfl,(sequence read).2⟩

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) :=
  NativeBranchAccessExample.Example entries table fs ∧
    (∃ z, perform opening pay = .ok z ∧ z.numeric.ledger.bal payer = none ∧
      z.numeric.ledger.bal vault = some SignedFunding.unit) ∧
    perform (listed opening payer.account) pay = .error .policy ∧
    perform (listed opening vault.account) pay = .error .policy ∧
    ∀ read, replies totals [ticket] [] attempts (restrict (listed opening payer.account) read) =
      [none,none,none,none] ∧ spent totals [ticket] [] attempts = [word 4]

theorem verified {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}
    (previous : NativeBranchAccessExample.Example entries table fs) : Example entries table fs := by
  refine ⟨previous,?_,rejected.1,rejected.2,fun read => (hidden read).2⟩
  obtain ⟨z,exec,before,after,_⟩ := NativePolicyExample.executed
  cases exec with
  | cons step tail => cases tail; exact ⟨_,step.ok,before,after⟩

end SoraSwap.NativeEscrowExample

