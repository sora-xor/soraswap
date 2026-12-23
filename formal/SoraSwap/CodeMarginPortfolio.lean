/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginProject

/-! Interleaved commands across all markets retain each admission policy
and the exact packet it admitted. These equalities also hold when vaults
overlap or the account paying into one market is another market's vault. -/
namespace SoraSwap.CodeMarginPortfolio
open CodeMarginBook (Book)
open CodeMarginRouting (Directory target attempt state)
open CodeMarginRegistry (Command next save)
open CodeMarginHistory (posted replay)
open Ledger (Admit Op Asset)

variable {n m k : Nat}

def batch (d : Directory) (b : Book n m k) : Command n m k → Admit n × List (Op n)
  | .register _ => (fun _ _ => false,[])
  | .call r =>
    (r.auth,match b.markets (target b r) with
     | none => []
     | some c => posted c (state b (target b r)) (attempt d b r c))

def commit (d : Directory) (b : Book n m k) (a : Command n m k) := (next d b a).getD b

def journal (d : Directory) : Book n m k → List (Command n m k) → List (Admit n × List (Op n))
  | _,[] => []
  | b,a :: xs => batch d b a :: journal d (commit d b a) xs

def ops (d : Directory) (b : Book n m k) (xs : List (Command n m k)) :=
  (journal d b xs).flatMap Prod.snd

def finish (d : Directory) (b : Book n m k) (xs : List (Command n m k)) :=
  xs.foldl (commit d) b

variable (d : Directory) (b : Book n m k)

theorem admitted (a : Command n m k) :
    Ledger.run (batch d b a).1 b.ledger (batch d b a).2 = some (commit d b a).ledger := by
  cases a with
  | register o =>
    unfold commit
    cases hit : next d b (.register o) with
    | none => rfl
    | some t =>
      obtain ⟨_,_,_,rfl⟩ := CodeMarginRegistry.registered.mp hit
      rfl
  | call r =>
    simp only [batch,commit,next,Option.bind_eq_bind]
    cases listed : b.markets (target b r) with
    | none => rfl
    | some c =>
      cases hit : CodeMarginHistory.execute c (state b (target b r)) (attempt d b r c) with
      | none => simp [posted,hit,Ledger.run]
      | some t =>
        have eq := CodeMarginHistory.successful hit
        have ledger : (save b r t).ledger = t.ledger := by
          unfold save
          cases meth : r.method with
          | account => rfl
          | penalty q =>
            obtain ⟨_,_,rfl⟩ := MarginExecution.penalty_change
              (CodeMarginHistory.penalty (p := q) (by exact meth) hit).2
            rfl
        simp only [posted,hit,Option.isSome_some,ite_true,Option.bind_some,
          Option.pure_def,Option.getD_some,ledger]
        exact eq

theorem single (a : Command n m k) :
    (batch d b a).2 = [] ∨ ∃ coin src dst q, 0 < q ∧
      (batch d b a).2 = [⟨coin,.transfer src dst q⟩] := by
  cases a with
  | register => exact .inl rfl
  | call r =>
    simp only [batch]
    cases b.markets (target b r) with
    | none => exact .inl rfl
    | some c =>
      rcases CodeMarginScale.transfers c (state b (target b r)) (attempt d b r c) with
        empty|⟨src,dst,q,positive,eq⟩
      · exact .inl empty
      · exact .inr ⟨c.asset,src,dst,q,positive,eq⟩

theorem invariant (a : Command n m k) :
    (commit d b a).ledger.supply = b.ledger.supply ∧
    (Ledger.Backed b.ledger → Ledger.Backed (commit d b a).ledger) := by
  have paid := admitted d b a
  constructor
  · funext coin
    rcases single d b a with silent|⟨asset,src,dst,q,_,eq⟩
    · rw [silent,Ledger.run] at paid
      rw [Option.some.inj paid]
    · rw [eq] at paid
      have bal := (Accounting.exact_batch coin src paid).2
      simpa [Accounting.sumFor,Ledger.issued,Ledger.destroyed] using bal
  · intro ok
    simpa [Ledger.commit,paid] using Ledger.batch_preserves (batch d b a).1 (batch d b a).2 ok

theorem exactRun (xs : List (Command n m k)) :
    let t := finish d b xs
    replay b.ledger (journal d b xs) = some t.ledger ∧ t.ledger.supply = b.ledger.supply ∧
    (Ledger.Backed b.ledger → Ledger.Backed t.ledger) := by
  induction xs generalizing b with
  | nil => exact ⟨rfl,rfl,id⟩
  | cons a xs ih =>
    obtain ⟨paid,supply,keep⟩ := ih (commit d b a)
    obtain ⟨fixed,backed⟩ := invariant d b a
    simp only [journal,replay,admitted,Option.bind_some]
    exact ⟨paid,supply.trans fixed,keep ∘ backed⟩

theorem wallet (xs : List (Command n m k)) (coin : Asset) (who : Fin n) :
    (finish d b xs).ledger.balance coin who + Accounting.sumFor coin (Ledger.debit who) (ops d b xs) =
      b.ledger.balance coin who + Accounting.sumFor coin (Ledger.credit who) (ops d b xs) := by
  induction xs generalizing b with
  | nil => rfl
  | cons a xs ih =>
    have now := (Accounting.exact_batch coin who (admitted d b a)).1
    have later := ih (commit d b a)
    simp only [ops,journal,finish,List.foldl_cons,List.flatMap_cons,Accounting.sumFor,
      List.map_append,List.sum_append] at now later ⊢
    omega

end SoraSwap.CodeMarginPortfolio
