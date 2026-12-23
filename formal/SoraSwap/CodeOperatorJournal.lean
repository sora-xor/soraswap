/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorApproval
import SoraSwap.CodeOperatorBatch

/-! Between changes of the operator settings and unbond requests, replay every posted payment
in order from a single opening book. Retain request tags, original ledger
policies, entry identities and snapshot continuity, including duplicates. -/
namespace SoraSwap.CodeOperatorJournal
open CodePolicy (Loaded)
open CodeOperatorHistory (Attempt)
open CodeOperatorApproval (Reproduced attempt reproduced)
open CodeOperatorBatch (run)
open CodeOperatorSelect (Registry)
open OperatorPosted (Manager Ready Applied)
open OperatorPosted (State)
open PostedHistory (Policy posted scan batch)
open MultiSigner (Row Step journal)
open SignerTimeline (Population)

variable {n m : Nat}

inductive Tracks (d : Policy n) (c : Manager n m) (file : CodeImage.File) (assets : Registry) :
    State n m → List (Row n) → List (Attempt n m) → State n m → Prop where
  | stop (s) : Tracks d c file assets s [] [] s
  | next {s v z x a r actor id i out op rows calls}
      (app : Applied d c s x v a r actor id i out) (ops : x.inv.ops = [op])
      (image : Reproduced file assets c s x v a actor id i out)
      (rest : Tracks d c file assets v rows calls z) :
      Tracks d c file assets s (⟨x.tag,x.inv.entry,op⟩ :: rows)
        (attempt c a x actor id i :: calls) z

variable {g : Loaded} {assets : Registry} {c : Manager n m} {d : Policy n}
  {s z : State n m} {p : Population} {xs : List (Step p n)}

theorem extract (ok : CodeOperatorImage.Checked g) (assets : Registry)
    (scanned : scan (OperatorPosted.step d c) s (posted s.ledger xs) = some z) :
    ∃ calls, Tracks d c g.file assets s (journal s.ledger xs) calls z := by
  induction xs generalizing s with
  | nil => cases scanned; exact ⟨[],.stop _⟩
  | cons e xs ih =>
    cases e with
    | observe e =>
      apply ih
      cases e with
      | send j event => cases event <;> exact scanned
      | _ => exact scanned
    | invoke x =>
      change scan _ s ((EffectAudit.batches s.ledger (.invoke x :: SignerAudit.inputs xs)).map batch)
        = some z at scanned
      rw [EffectAudit.batches] at scanned
      rw [journal]
      cases ran : Ledger.run x.inv.auth s.ledger x.inv.ops with
      | none =>
        rw [ran] at scanned
        exact ih scanned
      | some t =>
        by_cases empty : x.inv.ops = []
        · rw [empty,Ledger.run] at ran
          cases ran
          simp only [empty,Ledger.run,List.isEmpty_nil,ite_true] at scanned
          simp only [empty,List.map_nil,List.nil_append]
          exact ih scanned
        simp only [ran,List.isEmpty_iff,empty,ite_false,List.map_cons,scan] at scanned
        obtain ⟨v,step,rest⟩ := Option.bind_eq_some_iff.mp scanned
        obtain ⟨eq,a,r,actor,id,i,out,app⟩ := OperatorPosted.applied ran step
        obtain ⟨op,ops⟩ : ∃ op, x.inv.ops = [op] := by
          rw [app.payments] at empty ⊢
          cases h : out.receipt.flow <;> first | exact ⟨_,rfl⟩ | exact absurd (by rw [h]; rfl) empty
        rw [← eq] at rest ⊢
        obtain ⟨calls,tail⟩ := ih rest
        rw [ops]
        exact ⟨_,.next app ops (reproduced ok app) tail⟩

theorem replay {rows : List (Row n)} {calls : List (Attempt n m)}
    (matchRows : Tracks d c g.file assets s rows calls z) :
    rows.length = calls.length ∧
      run g.file assets s.book calls = (z.book,List.replicate calls.length true,rows.map Row.op) ∧
      CodeOperatorHistory.packets (CodeOperatorHistory.journal c.tick s.book calls) =
        rows.map Row.op := by
  induction matchRows with
  | stop => exact ⟨rfl,rfl,rfl⟩
  | next app ops image _ ih =>
    obtain ⟨done,state,q,_,seen,paid,_⟩ := image
    refine ⟨by simp [ih.1],?_,?_⟩
    · simp only [run,done,Option.getD_some,Option.isSome_some,ite_true,seen,Option.map_some,
        paid,ops,state,ih.2.1,List.length_cons,List.replicate_succ,List.map_cons,List.singleton_append]
    · have payment := app.payments.symm.trans ops
      have same : CodeOperatorHistory.payments = (OperatorPosted.payments (n := n)) := by
        funext flow; cases flow <;> rfl
      simp only [CodeOperatorHistory.journal,OperatorExecution.Projection.applyCall,attempt,
        app.executed,Option.getD_some,state,List.map_cons]
      rw [CodeOperatorHistory.packets,List.flatMap_cons,same,payment,List.singleton_append]
      exact congrArg _ ih.2.2

theorem full (ok : CodeOperatorImage.Checked g) (assets : Registry)
    (scanned : scan (OperatorPosted.step d c) s (posted s.ledger xs) = some z) :
    ∃ calls, Tracks d c g.file assets s (journal s.ledger xs) calls z ∧
      run g.file assets s.book calls =
        (z.book,List.replicate (journal s.ledger xs).length true,(journal s.ledger xs).map Row.op) ∧
      CodeOperatorHistory.packets (CodeOperatorHistory.journal c.tick s.book calls) =
        (journal s.ledger xs).map Row.op := by
  obtain ⟨calls,h⟩ := extract ok assets scanned
  obtain ⟨len,eq,trace⟩ := replay h
  exact ⟨calls,h,by rw [len,eq],trace⟩

end SoraSwap.CodeOperatorJournal
