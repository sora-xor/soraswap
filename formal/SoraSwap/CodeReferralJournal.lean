/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeReferralApproval
import SoraSwap.CodeReferralBatch

/-! Between changes of the member directory, replay every posted payment
in order from a single opening book. Retain request tags, original ledger
policies, entry identities and snapshot continuity, including duplicates. -/
namespace SoraSwap.CodeReferralJournal
open CodePolicy (Loaded)
open CodeReferralHistory (Attempt)
open CodeReferralApproval (Reproduced attempt reproduced)
open CodeReferralBatch (run)
open CodeReferralSelect (unit)
open ReferralPosted (Manager Ready Applied)
open ReferralExecution (Registry)
open PostedHistory (Policy posted scan batch)
open MultiSigner (Row Step journal)
open SignerTimeline (Population)

variable {n m : Nat}

inductive Tracks (d : Policy n) (c : Manager n m) (file : CodeImage.File) (digits : Option Nat) :
    Registry n m → List (Row n) → List (Attempt n m) → Registry n m → Prop where
  | stop (s) : Tracks d c file digits s [] [] s
  | next {s v z x a r actor id i op rows calls}
      (app : Applied d c s x v a r actor id i) (ops : x.inv.ops = [op])
      (image : Reproduced file digits c s x v actor id i)
      (rest : Tracks d c file digits v rows calls z) :
      Tracks d c file digits s (⟨x.tag,x.inv.entry,op⟩ :: rows)
        (attempt x actor id i :: calls) z

variable {g : Loaded} {digits : Option Nat} {c : Manager n m} {d : Policy n}
  {s z : Registry n m} {p : Population} {xs : List (Step p n)}

theorem extract (ok : CodeReferralImage.Checked g) (ticks : c.config.tick = unit digits)
    (initial : Ready c s)
    (scanned : scan (ReferralPosted.step d c) s (posted s.ledger xs) = some z) :
    ∃ calls, Tracks d c g.file digits s (journal s.ledger xs) calls z := by
  induction xs generalizing s with
  | nil => cases scanned; exact ⟨[],.stop _⟩
  | cons e xs ih =>
    cases e with
    | observe e =>
      apply ih initial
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
        exact ih initial scanned
      | some t =>
        by_cases empty : x.inv.ops = []
        · rw [empty,Ledger.run] at ran
          cases ran
          simp only [empty,Ledger.run,List.isEmpty_nil,ite_true] at scanned
          simp only [empty,List.map_nil,List.nil_append]
          exact ih initial scanned
        simp only [ran,List.isEmpty_iff,empty,ite_false,List.map_cons,scan] at scanned
        obtain ⟨v,step,rest⟩ := Option.bind_eq_some_iff.mp scanned
        obtain ⟨eq,a,r,actor,id,i,app⟩ := ReferralPosted.applied ran step
        obtain ⟨op,_,ops⟩ := app.payment
        have ready : Ready c v :=
          ⟨initial.1,(ReferralExecution.preserves initial.1 initial.2 app.executed).1⟩
        rw [← eq] at rest ⊢
        obtain ⟨calls,tail⟩ := ih ready rest
        rw [ops]
        exact ⟨_,.next app ops (reproduced ok ticks initial app) tail⟩

theorem replay {rows : List (Row n)} {calls : List (Attempt n m)}
    (matchRows : Tracks d c g.file digits s rows calls z) :
    rows.length = calls.length ∧
      run g.file digits c.config s calls = (z,List.replicate calls.length true,rows.map Row.op) := by
  induction matchRows with
  | stop => exact ⟨rfl,rfl⟩
  | next app ops image _ ih =>
    obtain ⟨done,q,_,seen,_,paid,_⟩ := image
    refine ⟨by simp [ih.1],?_⟩
    simp only [run,done,Option.getD_some,Option.isSome_some,ite_true,seen,Option.bind_some,
      paid,ops,ih.2,List.length_cons,List.replicate_succ,List.map_cons,List.singleton_append]

theorem full (ok : CodeReferralImage.Checked g) (ticks : c.config.tick = unit digits)
    (initial : Ready c s)
    (scanned : scan (ReferralPosted.step d c) s (posted s.ledger xs) = some z) :
    ∃ calls, Tracks d c g.file digits s (journal s.ledger xs) calls z ∧
      run g.file digits c.config s calls =
        (z,List.replicate (journal s.ledger xs).length true,(journal s.ledger xs).map Row.op) ∧
      CodeReferralHistory.packets c.config (CodeReferralHistory.journal c.config s calls) =
        (journal s.ledger xs).map Row.op := by
  obtain ⟨calls,h⟩ := extract ok ticks initial scanned
  obtain ⟨len,eq⟩ := replay h
  refine ⟨calls,h,by rw [len,eq],?_⟩
  rw [CodeReferralBatch.exactRun ok ticks initial.1 initial.2] at eq
  exact congrArg (fun y => y.2.2) eq

end SoraSwap.CodeReferralJournal
