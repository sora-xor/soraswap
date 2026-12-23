/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeReferralHistory
import SoraSwap.LedgerScale

/-!
Direct shares round down in indivisible reward ticks. The one parent
receives the remainder, equivalent to rounding its own rate up. Check
ledger-scale representability for the payment and the resulting pending
balances, independently of the cumulative lifetime counters.
-/
namespace SoraSwap.CodeReferralScale
open ReferralExecution (Config Registry valid Sound)
open CodeReferralHistory (Attempt permitted execute run journal packets payment line)
open LedgerScale (Safe AtScale checked tick)
open Ledger (Asset Op Admit)

variable {n m : Nat} {c : Config n} {s t : Registry n m} {a : Attempt n m}
  {base q : Nat} {sc : Asset → Nat}

def places (scale : Option Nat) := scale.getD 28

def unitSize (scale : Option Nat) := 10 ^ (28 - places scale)

theorem fallback : places none = 28 ∧ unitSize none = 1 := by decide +kernel

theorem precise (scale : Option Nat) (amount : Nat) :
    Pricing.down amount 1 (unitSize scale) = amount ↔ unitSize scale ∣ amount :=
  ReferralExecution.precision _ _

theorem split (cfg : valid c) (aligned : c.tick ∣ q) :
    let child := ReferralExecution.split c q
    let parent := q - child
    child ≤ q ∧ child + parent = q ∧ c.tick ∣ child ∧ c.tick ∣ parent ∧
    child * 10000 ≤ q * c.direct ∧ q * c.direct < (child + c.tick) * 10000 ∧
    q * c.parent ≤ parent * 10000 ∧ parent * 10000 < q * c.parent + c.tick * 10000 := by
  obtain ⟨le,total,cost,rest⟩ := Pricing.split_bps q c.direct c.tick cfg.2.1 cfg.2.2.2.2 aligned
  obtain ⟨lo,hi,_⟩ := Pricing.floor_spec (q * c.direct) 10000 c.tick (by decide) cfg.2.2.2.2
  have sum := congrArg (q * ·) cfg.2.2.2.1
  rw [Nat.mul_add] at sum
  dsimp only [ReferralExecution.split]
  exact ⟨le,by omega,cost,rest,lo,hi,by omega,by omega⟩

theorem wholeTicks (cfg : valid c) (aligned : c.tick ∣ q) :
    ReferralExecution.split c q = (q / c.tick * c.direct / 10000) * c.tick := by
  unfold ReferralExecution.split Pricing.down
  rw [← Nat.div_div_eq_div_mul,← Nat.mul_div_cancel_left (q / c.tick * c.direct) cfg.2.2.2.2]
  rw [← Nat.mul_assoc,Nat.mul_div_cancel' aligned]

theorem shares (cfg : valid c) (ticks : c.tick = tick sc c.asset) (fits : AtScale (sc c.asset) q) :
    let child := ReferralExecution.split c q
    AtScale (sc c.asset) child ∧ AtScale (sc c.asset) (q - child) := by
  obtain ⟨aligned,capacity⟩ := (LedgerScale.atScale_iff fits.1).mp fits
  rw [← ticks] at aligned
  obtain ⟨le,_,direct,rest,_⟩ := split cfg aligned
  rw [ticks] at direct rest
  exact ⟨LedgerScale.atScale fits.1 direct (Nat.lt_of_le_of_lt le capacity),
    LedgerScale.atScale fits.1 rest (Nat.lt_of_le_of_lt (Nat.sub_le _ _) capacity)⟩

def enforce (sc : Asset → Nat) (a : Attempt n m) :=
  {a with auth := checked sc a.auth}

private theorem transfer {l : Ledger.State n} (safe : Safe sc l) {coin : Asset}
    (aligned : tick sc coin ∣ q) (auth : Admit n) (x y : Fin n) :
    Ledger.step (checked sc auth) l ⟨coin,.transfer x y q⟩ =
      Ledger.step auth l ⟨coin,.transfer x y q⟩ := by
  simp [Ledger.step,checked,LedgerScale.amount,Ledger.issued,
    Nat.mod_eq_zero_of_dvd aligned,safe.capacity coin]

theorem sameExecution (ticks : c.tick = tick sc c.asset) (safe : Safe sc s.ledger)
    (sound : Sound c base s) (a : Attempt n m) :
    execute c s (enforce sc a) = execute c s a := by
  cases call : a.call with
  | bind =>
    simp [execute,permitted,enforce,call,ReferralExecution.execute]
  | claim =>
    have aligned := sound.rows.aligned a.member
    rw [ticks] at aligned
    simp only [execute,permitted,enforce,call,ReferralExecution.execute,transfer safe aligned]
  | accrue q found =>
    by_cases aligned : c.tick ∣ q
    · rw [ticks] at aligned
      simp only [execute,permitted,enforce,call,ReferralExecution.execute,transfer safe aligned]
    · simp [execute,permitted,enforce,call,ReferralExecution.execute,aligned]

def Fits (sc : Asset → Nat) (ops : List (Op n)) :=
  ∀ o ∈ ops, AtScale (sc o.asset) (LedgerScale.amount o.action)

private theorem checkedOps {ops : List (Op n)} {auth : Admit n} {l u : Ledger.State n}
    (safe : Safe sc l) (done : Ledger.run (checked sc auth) l ops = some u) :
    Safe sc u ∧ Fits sc ops := by
  induction ops generalizing l with
  | nil =>
    cases done
    exact ⟨safe,by simp [Fits]⟩
  | cons o ops ih =>
    obtain ⟨v,head,rest⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨_,fits,next⟩ := (LedgerScale.checked_step safe).mp head
    obtain ⟨last,tail⟩ := ih next rest
    refine ⟨last,fun a hit => ?_⟩
    rcases List.mem_cons.mp hit with rfl | mem
    · exact fits
    exact tail _ mem

theorem safeStep (ticks : c.tick = tick sc c.asset) (safe : Safe sc s.ledger)
    (sound : Sound c base s) (paid : execute c s a = some t) :
    let ops := payment c (line s a)
    Safe sc t.ledger ∧ Fits sc ops ∧ LedgerScale.FitsTrace sc a.auth s.ledger ops := by
  rw [← sameExecution ticks safe sound] at paid
  have ran : Ledger.run (checked sc a.auth) s.ledger (payment c (line s a)) = some t.ledger := by
    have done := CodeReferralHistory.moved paid
    simpa [enforce,payment,line] using done
  obtain ⟨next,fits⟩ := checkedOps safe ran
  exact ⟨next,fits,((LedgerScale.checked_run safe).mp ran).2⟩

theorem safeRun (cfg : valid c) (ticks : c.tick = tick sc c.asset) (safe : Safe sc s.ledger)
    (sound : Sound c base s) (xs : List (Attempt n m)) :
    run c s (xs.map (enforce sc)) = run c s xs ∧ Safe sc (run c s xs).1.ledger ∧
      Fits sc (packets c (journal c s xs)) := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,safe,by simp [Fits,journal,packets]⟩
  | cons a xs ih =>
    simp only [List.map_cons,run,journal,sameExecution ticks safe sound]
    cases hit : execute c s a with
    | none =>
      obtain ⟨eq,last,tail⟩ := ih safe sound
      simp only [eq]
      exact ⟨trivial,last,tail⟩
    | some out =>
      obtain ⟨next,legFits,_⟩ := safeStep ticks safe sound hit
      have nextSound := (ReferralExecution.preserves cfg sound (CodeReferralHistory.executed hit).2).1
      obtain ⟨eq,last,tail⟩ := ih next nextSound
      simp only [eq,packets,List.flatMap_cons]
      refine ⟨trivial,last,fun o mem => ?_⟩
      exact (List.mem_append.mp mem).elim (legFits o) (tail o)

theorem reserves (ticks : c.tick = tick sc c.asset) (safe : Safe sc s.ledger)
    (sound : Sound c base s) :
    AtScale (sc c.asset) (ReferralExecution.due s.book) ∧
    ∀ i, AtScale (sc c.asset) (s.book i).pending := by
  have bound := Nat.lt_of_le_of_lt (LedgerScale.balance_bound safe.backed c.asset c.treasury)
    (safe.capacity c.asset)
  have aligned := sound.rows.aligned
  rw [ticks] at aligned
  refine ⟨LedgerScale.atScale (safe.digits _) ?_ ?_,fun i =>
    LedgerScale.atScale (safe.digits _) (aligned i)
      (Nat.lt_of_le_of_lt (CodeReferralHistory.backedMember sound i) bound)⟩
  · unfold ReferralExecution.due
    induction List.finRange m with
    | nil => exact Nat.dvd_zero _
    | cons i ls ih => exact Nat.dvd_add (aligned i) ih
  · rw [sound.custody] at bound
    omega

end SoraSwap.CodeReferralScale
