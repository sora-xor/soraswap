/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrincipalAudit
import SoraSwap.SourceCertificate

/-! Recalculate the order, final balances and unused limits offline.
No invocation results, used amounts or secret keys are required.
The reconstruction does not exercise grants or submit a transaction. -/
namespace SoraSwap.PrincipalReplay
open PrincipalLimits
open SharedCheck (Keys)
open SourceBatch (Inputs)
open SourceAudit (reconstruct)
open SourceReplay (requests)
open SourceCertificate (Result)
open PostedHistory (Batch posted)
open SignerTimeline (Population)
open MultiSigner (Step ledger)
open Ledger (State)

variable {n : Nat} {p : Population} {s t : State n} {env : Inputs n}
    {book unused : List (Ticket n)} {xs : List (Step p n)}
    {pk : Keys} {ks : List RequestBook.Ticket}

def replay (env : Inputs n) (pk : Keys) (s : State n) (book : List (Ticket n))
    (ks : List RequestBook.Ticket) : Option (State n × List (Ticket n)) := do
  let bs ← reconstruct env ks
  let rest ← run pk book bs
  let closing ← Ledger.run (fun _ _ => true) s (bs.flatMap Batch.ops)
  return (closing,rest)

theorem accepted : replay env pk s book ks = some (t,unused) ↔
    ∃ bs, reconstruct env ks = some bs ∧ run pk book bs = some unused ∧
      Ledger.run (fun _ _ => true) s (bs.flatMap Batch.ops) = some t := by
  simp [replay,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨bs,h,rest,r,last,l,rfl,rfl⟩
    exact ⟨bs,h,r,l⟩
  · rintro ⟨bs,h,r,l⟩
    exact ⟨bs,h,_,r,_,l,rfl,rfl⟩

theorem exact (result : Result env s xs) :
    replay env p.verification s book (requests s xs) = some (t,unused) ↔
      t = ledger s xs ∧ run p.verification book (posted s xs) = some unused := by
  have paid := result.exact.exactState
  rw [SourceReplay.replay,result.exact.exactBatches] at paid
  simp only [Option.bind_eq_bind,Option.bind_some] at paid
  rw [accepted]
  simp [result.exact.exactBatches,paid,eq_comm,and_comm]

theorem bound (result : Result env s xs)
    (pass : replay env p.verification s book (requests s xs) = some (t,unused)) (u : Bucket n) :
    SourceBudget.amount env u.1 (metric u.2) (requests s xs) +
      TicketLedger.cap u unused ≤ TicketLedger.cap u book := by
  rw [result.actual]
  exact PrincipalTotals.bounded (PrincipalTotals.exactTotals ((exact result).mp pass).2) u

theorem agree {q : Population} {zs : List (Step q n)} {rest : List (Ticket n)}
    (left : Result env s xs) (right : Result env s zs)
    (same : requests s xs = requests s zs) (keys : p.verification = q.verification)
    (a : run p.verification book (posted s xs) = some unused)
    (b : run q.verification book (posted s zs) = some rest) :
    posted s xs = posted s zs ∧ ledger s xs = ledger s zs ∧ unused = rest := by
  have one := (exact left).mpr ⟨rfl,a⟩
  have two := (exact right).mpr ⟨rfl,b⟩
  have eq := left.exact.exactBatches
  rw [same] at eq
  rw [same,keys] at one
  exact ⟨Option.some.inj (eq.symm.trans right.exact.exactBatches),
    Prod.mk.inj (Option.some.inj (one.symm.trans two))⟩

end SoraSwap.PrincipalReplay
