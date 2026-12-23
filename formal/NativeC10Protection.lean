/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Debits
import NativeC10Owners
import NativeC10Privacy

/-!
Check the retained rows and transaction result without requesting internal
handler states or a proposed split of their events. For selected accounts,
require direct authority and zero auxiliary debits on every balance key.
-/
namespace SoraSwap.NativeC10Protection
open Iroha (AccountId AssetKey LedgerEvent replay)
open NativeC10Routing (Domains rules actor)
open NativeC10Transaction (settle)
open NativeC10Audit (Prefixes)
open NativeC10Privacy (View observe)
open NativeC10Debits (outgoing allowance)
open NativeC10Charges (within)
open NativeScale (Layout Matches)
open NativeProgram (Store Call)
open NativeDirect (Row segments direct)
open NativeWallet (paid volume)
open NativeEffects (trace)
open CodeC10HostQueue (Input State Pricing change stamp)
open CodeC10Queue (Valid Catalog)
open CodeC10HostBatch (run prepared)
open CodeC10HostLimits (suffix)
open CodeC10Exposure (Run Checked Literals ops)
open CodeC10HostFrame (Word)

variable {n : Nat}

def check (m : Layout n) (protect : AccountId → Bool) (limit : AssetKey → Nat)
    (l : Iroha.Ledger) (os : List (Ledger.Op n)) (tr : View n) : Bool :=
  match tr.outcome with
  | some ⟨none,log⟩ =>
    NativeC10Owners.owners m protect tr.host.rows &&
      within l (os.map m.event) log (allowance protect limit)
  | _ => false

structure Protected (m : Layout n) (protect : AccountId → Bool) (limit : AssetKey → Nat)
    (w v : Store) (os : List (Ledger.Op n)) (rs : List Row) (log : List LedgerEvent) : Prop where
  owners : direct protect rs = true
  charges : ∀ k, NativePosting.auxiliary Native.debit k w.numeric.ledger
    (NativeC10Settlement.tagged rs) ≤ allowance protect limit k
  exactDebits : ∀ k : AssetKey, protect k.account = true →
    outgoing k w.numeric.ledger log = (os.map m.event).filter (fun e => decide (0 < paid k e)) ∧
    Native.total Native.debit k w.numeric.ledger log = volume (paid k) (os.map m.event)
  absent : ∀ k : AssetKey, protect k.account = true → k.account ∉ rs.map Row.actor →
    ∀ pre post, log = pre ++ post →
      ∃ mid, replay pre w.numeric.ledger = .ok mid ∧ w.numeric.ledger.amount k ≤ mid.amount k ∧
        Native.total Native.debit k w.numeric.ledger pre = 0
  complete : replay log w.numeric.ledger = .ok v.numeric.ledger

variable {m : Layout n} {d : Domains} {w v : Store} {tr : View n}
  {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry} {table : CodeC10Dispatch.Table}
  {names : CodePublicFrame.Names n} {lit : Literals} {r : Run n Word} {xs : List (Input n)}
  {s : State n} {fees : Pricing n} {query : Option Catalog}
  {protect : AccountId → Bool} {limit : AssetKey → Nat}

theorem accepted (ok : CodeC10Coverage.Verified files bundle table)
    (h : Checked files bundle names lit r) (events : xs.map Input.event = r.calls)
    (ready : prepared r.d.resolve xs) (valid : Valid change s.queued)
    (seen : observe m d w query fees s xs = some tr)
    (layout : ∀ row ∈ tr.host.rows, NativeC10Host.consistent m row.instruction)
    (routing : NativeC10Scope.Opening m (rules w) r.s (ops r))
    (start : w.consistent) (prior : Matches m r.s w.numeric.ledger)
    (aligned : NativePolicy.Aligned m r.s w)
    (pass : check m protect limit w.numeric.ledger (ops r) tr = true) :
    ∃ v cs rs log, tr.outcome = some ⟨none,log⟩ ∧
      settle m d w tr.host.rows = some (v,⟨none,log⟩) ∧
      Prefixes m d w v r.s (MultiSigner.ledger r.s r.xs) tr.host.rows (ops r) cs rs ∧
      v.consistent ∧ rs.map Row.actor = xs.map (fun i => AccountId.mk (stamp i.origin).authority) ∧
      log = trace (segments rs) ∧ Protected m protect limit w v (ops r) rs log := by
  cases sent : run query fees s xs with
  | none => simp [observe,CodeC10HostCapture.actual,sent] at seen
  | some pair =>
    obtain ⟨t,gs⟩ := pair
    simp only [observe,CodeC10HostCapture.actual,sent,Option.map_some,Option.some.injEq] at seen
    subst tr
    cases posted : settle m d w (suffix s t) with
    | none => simp [check,NativeC10Privacy.attach,posted] at pass
    | some pair =>
      obtain ⟨v,err,log⟩ := pair
      cases err with
      | some err => simp [check,NativeC10Privacy.attach,posted] at pass
      | none =>
        simp only [check,NativeC10Privacy.attach,posted,Option.map_some,Bool.and_eq_true] at pass
        obtain ⟨cs,rs,all,final,people,eq,replayed⟩ :=
          NativeC10Release.accepted ok h events ready valid sent layout routing start prior aligned posted
        have directPay := (NativeC10Owners.checked all.all).mp pass.1
        have bounds := (NativeC10Charges.checked all.endState eq).mp pass.2
        exact ⟨v,cs,rs,log,by simp [NativeC10Privacy.attach,posted],posted,all,final,people,eq,
          directPay,bounds,fun _ safe => NativeC10Debits.exactDebits all.endState eq pass.2 safe,
          fun _ safe missing _ _ cut =>
            NativeC10Debits.absent all.endState eq pass.2 directPay safe missing cut,
          replayed⟩

end SoraSwap.NativeC10Protection
