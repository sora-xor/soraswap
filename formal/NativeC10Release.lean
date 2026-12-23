/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Scope
import NativeC10Transaction

/-!
End of the modeled principal transaction. Matching, successful executions
derive their complete accounting, trace and authority sequence. Every
committed definition with the ordinary SALE profile has at most one mint.
-/
namespace SoraSwap.NativeC10Release
open NativeC10Routing (Domains rules)
open NativeC10Transaction (settle Record)
open NativeC10Audit (Prefixes)
open NativeScale (Layout Matches)
open NativeProgram (Store)
open NativeDirect (segments Row)
open NativeEffects (trace)
open CodeC10HostQueue (Input State Pricing change stamp project)
open CodeC10Queue (Valid Catalog)
open CodeC10HostBatch (run prepared)
open CodeC10HostLimits (suffix)
open CodeC10Exposure (Run Checked Literals ops)
open CodeC10HostFrame (Word)

variable {n : Nat} {m : Layout n} {d : Domains} {w v : Store}
  {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry} {table : CodeC10Dispatch.Table}
  {names : CodePublicFrame.Names n} {lit : Literals} {r : Run n Word} {xs : List (Input n)}
  {s t : State n} {gs : List Nat} {fees : Pricing n} {query : Option Catalog}

theorem accepted (ok : CodeC10Coverage.Verified files bundle table)
    (h : Checked files bundle names lit r) (events : xs.map Input.event = r.calls)
    (ready : prepared r.d.resolve xs) (valid : Valid change s.queued)
    (sent : run query fees s xs = some (t,gs))
    (layout : ∀ row ∈ suffix s t, NativeC10Host.consistent m row.instruction)
    (routing : NativeC10Scope.Opening m (rules w) r.s (ops r))
    (start : w.consistent)
    (prior : Matches m r.s w.numeric.ledger) (aligned : NativePolicy.Aligned m r.s w)
    {log : List Iroha.LedgerEvent}
    (posted : settle m d w (suffix s t) = some (v,⟨none,log⟩)) :
    ∃ cs rs, Prefixes m d w v r.s (MultiSigner.ledger r.s r.xs)
      (suffix s t) (ops r) cs rs ∧ v.consistent ∧
      rs.map Row.actor = xs.map (fun i => Iroha.AccountId.mk (stamp i.origin).authority) ∧
      log = trace (segments rs) ∧ Iroha.replay log w.numeric.ledger = .ok v.numeric.ledger := by
  have computed : NativeC10Handlers.apply m d w (suffix s t) = some v := by
    unfold settle at posted
    unfold NativeC10Handlers.apply
    cases hit : NativeC10Handlers.calls m d (suffix s t) with
    | none => rw [hit] at posted; contradiction
    | some cs =>
      cases exe : NativeProgram.run w cs <;>
        simp [hit,NativeProgram.commit,exe] at posted ⊢
      exact congrArg some posted.1
  obtain ⟨_,proj,post⟩ := CodeC10HostAudit.refinement ok query fees h events ready valid
  have rows : (suffix s t).mapM (fun e => project e.instruction) = some (ops r) := by
    rw [suffix,(post _ _ sent).2.1,List.drop_left]
    exact proj
  have scopes := NativeC10Scope.automatic routing rows (CodePublicLog.posted _ _)
  obtain ⟨cs,rs,all,consistent,people⟩ := NativeC10Audit.checked ok h events ready valid sent
    layout scopes start prior aligned computed
  have traceEq := NativeC10Transaction.settled all.all
  rw [posted] at traceEq
  cases traceEq
  exact ⟨cs,rs,all,consistent,people,rfl,all.all.executed.history.segmented.replayed⟩

end SoraSwap.NativeC10Release
