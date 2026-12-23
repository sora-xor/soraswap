/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeReferralCommit
import SoraSwap.CodeReferralScale

/-! Execute any number of mixed calls, with fresh permissions and
admission policy at each position. Collect only committed packets. -/
namespace SoraSwap.CodeReferralBatch
open CodeReferralSelect (unit)
open CodeReferralCommit (execute proposal post posted effects)
open CodeReferralHistory (Attempt journal packets payment line accepted Funded)
open ReferralExecution (Config Registry Sound Fixed Ranked valid initial due)
open CodePolicy (Loaded)
open Ledger (Op)

variable {n m : Nat}

def run (file : CodeImage.File) (digits : Option Nat) (c : Config n) :
    Registry n m → List (Attempt n m) → Registry n m × List Bool × List (Op n)
  | s,[] => (s,[],[])
  | s,a :: xs =>
    let result := execute file digits c s a
    let next := run file digits c (result.getD s) xs
    let ops := if result.isSome then
        ((proposal file digits c s a).bind (·.op)).toList else []
    (next.1,result.isSome :: next.2.1,ops ++ next.2.2)

variable {x : Loaded} {digits : Option Nat} {c : Config n} {base : Nat}
  {s t v : Registry n m} {a b : Attempt n m}

theorem exactRun (ok : CodeReferralImage.Checked x) (ticks : c.tick = unit digits)
    (cfg : valid c) (safe : Sound c base s) (xs : List (Attempt n m)) :
    run x.file digits c s xs =
      ((CodeReferralHistory.run c s xs).1,(CodeReferralHistory.run c s xs).2,
        packets c (journal c s xs)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [run,CodeReferralHistory.run,journal]
    have eq := posted (a := a) ok ticks safe.rows
    cases hit : CodeReferralHistory.execute c s a with
    | none =>
      simp only [eq,hit,Option.getD_none,Option.isSome_none,ih safe]
      rfl
    | some t =>
      have success := eq.trans hit
      obtain ⟨_,p,_,seen,_,op,_⟩ := CodeReferralCommit.applied ok success
      have next := (ReferralExecution.preserves cfg safe (CodeReferralHistory.executed hit).2).1
      simp only [success,Option.getD_some,Option.isSome_some,ih next,ite_true,seen,
        Option.bind_some,op,packets,List.flatMap_cons]

theorem accounting (ok : CodeReferralImage.Checked x) (ticks : c.tick = unit digits)
    (cfg : valid c) (safe : Sound c base s) (xs : List (Attempt n m)) :
    let y := run x.file digits c s xs
    Sound c base y.1 ∧ Fixed s.book y.1.book ∧ y.1.ledger.supply = s.ledger.supply ∧
      y.1.ledger.balance c.asset c.treasury = base + due y.1.book ∧ y.2.1.length = xs.length ∧
      CodeReferralHistory.replay c s.ledger (journal c s xs) = some y.1.ledger := by
  rw [exactRun ok ticks cfg safe]
  obtain ⟨a,b,d,e,f⟩ := CodeReferralHistory.accounting cfg safe xs
  exact ⟨a,b,d,e,f,CodeReferralHistory.replayExact ..⟩

theorem fresh (ok : CodeReferralImage.Checked x) (ticks : c.tick = unit digits)
    (cfg : valid c) {l : Ledger.State n} (safe : Ledger.Backed l) (xs : List (Attempt n m)) :
    let y := run x.file digits c (initial l m) xs
    Sound c (l.balance c.asset c.treasury) y.1 ∧ Ranked y.1.book ∧
      y.1.ledger.supply = l.supply ∧ Funded c y.1 := by
  rw [exactRun ok ticks cfg (ReferralExecution.started m safe)]
  obtain ⟨a,b,d⟩ := CodeReferralHistory.deployed cfg safe xs
  exact ⟨a,b,d,CodeReferralHistory.funded (fun _ h => by cases h) xs⟩

theorem wallet (ok : CodeReferralImage.Checked x) (ticks : c.tick = unit digits)
    (cfg : valid c) (safe : Sound c base s) (xs : List (Attempt n m))
    (coin : Ledger.Asset) (who : Fin n) :
    let y := run x.file digits c s xs
    y.1.ledger.balance coin who + Accounting.sumFor coin (Ledger.debit who) y.2.2 =
      s.ledger.balance coin who + Accounting.sumFor coin (Ledger.credit who) y.2.2 := by
  rw [exactRun ok ticks cfg safe]
  exact CodeReferralHistory.wallet ..

theorem ownerBalance (ok : CodeReferralImage.Checked x) (ticks : c.tick = unit digits)
    (cfg : valid c) (safe : Sound c base s) (xs : List (Attempt n m))
    (who : Fin n) (away : who ≠ c.treasury) :
    let ls := journal c s xs
    (run x.file digits c s xs).1.ledger.balance c.asset who +
        (ls.map (CodeReferralHistory.contribution who)).sum =
      s.ledger.balance c.asset who + (ls.map (CodeReferralHistory.received who)).sum := by
  rw [exactRun ok ticks cfg safe]
  exact CodeReferralHistory.userBalance c s xs who away

theorem scale (ok : CodeReferralImage.Checked x) (ticks : c.tick = unit digits)
    (cfg : valid c) (safe : Sound c base s) (xs : List (Attempt n m))
    {sc : Ledger.Asset → Nat} (scale : sc c.asset = digits.getD 28)
    (fits : LedgerScale.Safe sc s.ledger) :
    let y := run x.file digits c s xs
    LedgerScale.Safe sc y.1.ledger ∧ CodeReferralScale.Fits sc y.2.2 := by
  rw [exactRun ok ticks cfg safe]
  have same : c.tick = LedgerScale.tick sc c.asset := by rw [LedgerScale.tick,scale]; exact ticks
  obtain ⟨_,last,fit⟩ := CodeReferralScale.safeRun cfg same fits safe xs
  exact ⟨last,fit⟩

theorem rejectedOmitted (ok : CodeReferralImage.Checked x) (ticks : c.tick = unit digits)
    (cfg : valid c) (safe : Sound c base s) (xs : List (Attempt n m)) :
    let y := run x.file digits c s xs
    let keep := accepted xs y.2.1
    run x.file digits c s keep = (y.1,List.replicate keep.length true,y.2.2) := by
  simp only [exactRun ok ticks cfg safe]
  obtain ⟨eq,trace⟩ := CodeReferralHistory.omitRejected c s xs
  rw [eq,trace]

theorem payable (ok : CodeReferralImage.Checked x) (ticks : c.tick = unit digits)
    (safe : Sound c base s) (cash : Funded c s) (claim : a.call = .claim) :
    (∃ t, execute x.file digits c s a = some t) ↔
    a.assetOps ∧ (s.book a.member).owner = some a.actor ∧ 0 < (s.book a.member).pending ∧
    c.threshold ≤ (s.book a.member).pending ∧ c.treasury ≠ a.actor ∧
    a.auth s.ledger ⟨c.asset,.transfer c.treasury a.actor (s.book a.member).pending⟩ := by
  simp only [posted ok ticks safe.rows]
  exact CodeReferralHistory.available safe cash claim

theorem reclaimed (ok : CodeReferralImage.Checked x) (ticks : c.tick = unit digits)
    (cfg : valid c) (safe : Sound c base s)
    (first : execute x.file digits c s a = some t) (claim : a.call = .claim)
    (xs : List (Attempt n m)) (next : execute x.file digits c (run x.file digits c t xs).1 b = some v)
    (again : b.call = .claim) (same : a.member = b.member) :
    let r := (run x.file digits c t xs).1.book a.member
    a.actor = b.actor ∧ 0 < r.pending ∧
    r.pending + ((journal c t xs).map (CodeReferralHistory.payout a.member)).sum =
      ((journal c t xs).map (CodeReferralHistory.reward c a.member)).sum := by
  rw [posted ok ticks safe.rows] at first
  have start := (ReferralExecution.preserves cfg safe (CodeReferralHistory.executed first).2).1
  rw [posted ok ticks (accounting ok ticks cfg start xs).1.rows] at next
  simp only [exactRun ok ticks cfg start] at next ⊢
  exact CodeReferralHistory.again cfg safe first claim xs next again same

end SoraSwap.CodeReferralBatch
