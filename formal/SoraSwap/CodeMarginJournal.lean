/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginApproval
import SoraSwap.CodeMarginBatch

/-! Ordered replay for one uninterrupted segment of positive posted
payments. A control change or zero seizure needs a fresh opening book.
Denied ledger batches are omitted. Duplicate tags remain distinct rows. -/
namespace SoraSwap.CodeMarginJournal
open CodePolicy (Loaded)
open CodeMarginHistory (Attempt)
open CodeMarginApproval (Reproduced attempt reproduced projected)
open CodeMarginBatch (Tags run)
open MarginPosted (Manager Applied State)
open PostedHistory (Policy posted scan batch)
open MultiSigner (Row Step journal)
open SignerTimeline (Population)

variable {n m : Nat}

inductive Tracks (d : Policy n) (c : Manager n m) (file : CodeImage.File) :
    State n m → List (Row n) → List (Attempt n m) → State n m → Prop where
  | stop (s) : Tracks d c file s [] [] s
  | next {s v z x a r actor id i out op rows calls}
      (app : Applied d c s x v a r actor id i out) (ops : x.inv.ops = [op])
      (image : ∀ flags, Reproduced file flags c s x v a actor id i out)
      (rest : Tracks d c file v rows calls z) :
      Tracks d c file s (⟨x.tag,x.inv.entry,op⟩ :: rows) (attempt c a x actor id i :: calls) z

variable {g : Loaded} {c : Manager n m} {d : Policy n}
  {s z : State n m} {p : Population} {xs : List (Step p n)}

theorem extract (ok : CodeMarginImage.Checked g)
    (scanned : scan (MarginPosted.step d c) s (posted s.ledger xs) = some z) :
    ∃ calls, Tracks d c g.file s (journal s.ledger xs) calls z := by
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
        obtain ⟨eq,a,r,actor,id,i,out,app⟩ := MarginPosted.applied ran step
        rw [← eq] at rest ⊢
        obtain ⟨calls,tail⟩ := ih rest
        rw [app.payments]
        exact ⟨_,.next app app.payments (fun _ => reproduced ok app) tail⟩

variable {rows : List (Row n)} {calls : List (Attempt n m)}

theorem replay (tags : Tags n m) (matchRows : Tracks d c g.file s rows calls z) :
    rows.length = calls.length ∧
      run g.file tags c.config s calls = (z,List.replicate calls.length true,rows.map Row.op) ∧
      CodeMarginHistory.journal c.config s calls = rows.map Row.op := by
  induction matchRows with
  | stop => exact ⟨rfl,rfl,rfl⟩
  | @next s v z x a r actor id i out op rows calls app ops image _ ih =>
    obtain ⟨done,_,q,_,seen,paid,_⟩ := image (tags s (attempt c a x actor id i))
    refine ⟨by simp [ih.1],?_,?_⟩
    · simp only [run,CodeMarginCommit.posted,done,Option.getD_some,Option.isSome_some,ite_true,
        seen,Option.map_some,paid,ops,ih.2.1,List.length_cons,List.replicate_succ,List.map_cons,
        List.singleton_append]
    · obtain ⟨hit,packet⟩ := projected app
      simp only [CodeMarginHistory.journal,CodeMarginHistory.posted,CodeMarginHistory.commit,hit,
        Option.getD_some,Option.isSome_some,ite_true,packet,ops,ih.2.2,List.map_cons,List.singleton_append]

theorem permissions (matchRows : Tracks d c g.file s rows calls z) :
    ∀ b ∈ calls, CodeMarginHistory.role b.method = .assetOps ∧ b.granted .assetOps = true ∧
      ∃ i, b.method = .account i ∧ MarginExecution.Aligned c.config i := by
  induction matchRows with
  | stop => simp
  | next app _ _ _ ih =>
    intro b mem
    rcases List.mem_cons.mp mem with rfl | tail
    · obtain ⟨role,grant,_⟩ := CodeMarginApproval.permission app
      exact ⟨role,grant,_,rfl,app.aligned⟩
    · exact ih b tail

theorem full (ok : CodeMarginImage.Checked g)
    (scanned : scan (MarginPosted.step d c) s (posted s.ledger xs) = some z) :
    ∃ calls, Tracks d c g.file s (journal s.ledger xs) calls z ∧
      (∀ tags, run g.file tags c.config s calls =
        (z,List.replicate (journal s.ledger xs).length true,(journal s.ledger xs).map Row.op)) ∧
      CodeMarginHistory.journal c.config s calls = (journal s.ledger xs).map Row.op := by
  obtain ⟨calls,h⟩ := extract ok scanned
  refine ⟨calls,h,fun tags => ?_,(replay (fun _ _ => ⟨false,false,false⟩) h).2.2⟩
  obtain ⟨len,eq,_⟩ := replay tags h
  rw [len,eq]

end SoraSwap.CodeMarginJournal
