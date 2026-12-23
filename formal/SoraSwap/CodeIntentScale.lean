/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentHistory
import SoraSwap.CodeIntentSelect
import SoraSwap.LedgerScale

/-!
Intent fees are floored in whole input ticks. The input and output checks,
together with the alignment of existing deposits, suffice for all actual
transfers, including the solver payment and treasury share. The additional
ledger admission check preserves both successes and failures.
-/
namespace SoraSwap.CodeIntentScale
open Escrow (Config State Offer Valid Sound Row)
open EscrowExecution (Call Context Result)
open EscrowExecution.Projection (execute perform resolve accept finish fund move)
open EscrowJournal (leg booked record)
open CodeIntentHistory (Attempt run accepted packets Local)
open LedgerScale (Aligned AtScale Safe checked)
open Ledger (Asset Admit Op)

theorem exact (q tick : Nat) : q / tick * tick = q ↔ tick ∣ q :=
  ⟨fun h => ⟨q / tick, h.symm.trans (Nat.mul_comm _ _)⟩, Nat.div_mul_cancel⟩

theorem split (amount bps tick : Nat) (positive : 0 < tick) (range : bps ≤ 10000)
    (aligned : tick ∣ amount) :
    let fee := Pricing.down (amount * bps) 10000 tick
    fee ≤ amount ∧ amount - fee + fee = amount ∧ tick ∣ fee ∧ tick ∣ (amount - fee) ∧
    fee * 10000 ≤ amount * bps ∧ amount * bps < (fee + tick) * 10000 := by
  obtain ⟨le,total,cost,net⟩ := Pricing.split_bps amount bps tick range positive aligned
  obtain ⟨lo,hi,_⟩ := Pricing.floor_spec (amount * bps) 10000 tick (by decide) positive
  exact ⟨le,total,cost,net,lo,hi⟩

/-- Computing the fee in the asset's own indivisible units and then
converting back to principal units gives the same floor. -/
theorem wholeTicks (amount bps tick : Nat) (positive : 0 < tick) (aligned : tick ∣ amount) :
    Pricing.down (amount * bps) 10000 tick = (amount / tick * bps / 10000) * tick := by
  unfold Pricing.down
  rw [← Nat.div_div_eq_div_mul,← Nat.mul_div_cancel_left (amount / tick * bps) positive]
  rw [← Nat.mul_assoc, Nat.mul_div_cancel' aligned]

theorem endpoints (amount bps tick : Nat) (positive : 0 < tick) (range : bps ≤ 10000)
    (aligned : tick ∣ amount) :
    let fee := Pricing.down (amount * bps) 10000 tick
    (fee = 0 ↔ amount * bps < tick * 10000) ∧
    (fee = amount ↔ amount = 0 ∨ bps = 10000) := by
  obtain ⟨_,_,cost,_,lo,hi⟩ := split amount bps tick positive range aligned
  dsimp only
  constructor
  · constructor
    · intro h
      rwa [h,Nat.zero_add] at hi
    intro small
    by_cases ne : Pricing.down (amount * bps) 10000 tick = 0
    · exact ne
    have enough := Nat.le_of_dvd (Nat.pos_of_ne_zero ne) cost
    omega
  constructor
  · intro h
    rw [h] at lo
    by_cases zero : amount = 0
    · exact .inl zero
    exact .inr (Nat.le_antisymm range (Nat.le_of_mul_le_mul_left lo (Nat.pos_of_ne_zero zero)))
  · rintro (rfl | rfl)
    · simp [Pricing.down]
    rw [wholeTicks _ _ _ positive aligned, Nat.mul_div_cancel _ (by decide), Nat.div_mul_cancel aligned]

variable {n : Nat} {sc : Asset → Nat} {c : Config n} {s t : State n} {ctx : Context n}
  {id : Nat} {i : Call n} {out : Result n} {auth : Admit n} {l u : Ledger.State n}
  {a : Asset} {x y : Fin n} {q : Nat}

def strict (sc : Asset → Nat) (ctx : Context n) :=
  {ctx with auth := checked sc ctx.auth}

def enforce (sc : Asset → Nat) (a : Attempt n) :=
  {a with ctx := strict sc a.ctx}

private theorem sameMove (safe : Safe sc l) (aligned : LedgerScale.tick sc a ∣ q)
    (auth : Admit n) (x y : Fin n) :
    move (checked sc auth) l a x y q = move auth l a x y q := by
  simp [move,Ledger.step,checked,LedgerScale.amount,Ledger.issued,
    Nat.mod_eq_zero_of_dvd aligned,safe.capacity a]

private theorem advance (safe : Safe sc l) (aligned : LedgerScale.tick sc a ∣ q)
    (ok : move auth l a x y q = some u) : Safe sc u := by
  have paid := EscrowExecution.move_iff.mp ok
  unfold Escrow.Move at paid
  split at paid
  · exact paid ▸ safe
  exact LedgerScale.preserve (o := ⟨a,.transfer x y q⟩) safe aligned (by simpa [Ledger.issued] using safe.capacity a) paid.2

private theorem close (ticks : c.tick = LedgerScale.tick sc) (safe : Safe sc s.ledger)
    (sound : Sound c s) (localBook : Local s) (ctx : Context n) (r : Row n)
    (seen : s.book id = some r) (i : Call n) :
    resolve c (strict sc ctx) s id r i = resolve c ctx s id r i := by
  obtain ⟨output,minimum,bps,nonce,terms⟩ := localBook id r seen
  have valid := sound.2 id r seen
  simp only [Valid,terms] at valid
  have input := valid.2.2.2.2.2
  have parts := split r.terms.amount bps (c.tick r.terms.asset)
    (c.positive _) valid.2.2.2.1 input
  rw [ticks] at input
  cases i with
  | cancel => simp [resolve,strict,sameMove safe input]; rfl
  | fill amount =>
    simp only [resolve,terms,strict,EscrowExecution.Projection.precise]
    refine ite_congr rfl ?_ ?_
    · intro guard
      have outputAligned := (exact amount _).mp guard.2.2.2.2
      have cost := parts.2.2.1
      have net := parts.2.2.2.1
      unfold Pricing.down at cost net
      rw [ticks] at outputAligned cost net ⊢
      have delivery : LedgerScale.tick sc output ∣
          (if ctx.actor ≠ r.terms.owner then amount else 0) := by
        split <;> first | assumption | exact Nat.dvd_zero _
      erw [sameMove safe delivery]
      cases one : move ctx.auth s.ledger output ctx.actor r.terms.owner
          (if ctx.actor ≠ r.terms.owner then amount else 0) with
      | none => rfl
      | some l =>
        have first := advance safe delivery one
        simp only [Option.bind_some]
        rw [sameMove first net]
        cases two : move ctx.auth l r.terms.asset c.custody ctx.actor
            (r.terms.amount - r.terms.amount * bps / (LedgerScale.tick sc r.terms.asset * 10000) *
              LedgerScale.tick sc r.terms.asset) with
        | none => rfl
        | some u =>
          simp only [Option.bind_some]
          rw [sameMove (advance first net two) cost]
          rfl
    intro; rfl
  | trigger =>
    cases h : ctx.eventCode <;> simp [resolve,strict,h,accept,terms]
  | _ => simp [resolve,accept,terms]

theorem sameExecution (ticks : c.tick = LedgerScale.tick sc) (safe : Safe sc s.ledger)
    (sound : Sound c s) (localBook : Local s) (ctx : Context n) (id : Nat) (i : Call n) :
    execute .router c (strict sc ctx) s id i = execute .router c ctx s id i := by
  have same : (strict sc ctx).assetOps = ctx.assetOps := rfl
  rw [execute,execute,same]
  split
  · cases i with
    | openIntent =>
      simp only [perform,strict]
      split
      · rename_i guards
        have aligned := EscrowExecution.precision guards.2.2.2.2.2.2.2.2
        rw [ticks] at aligned
        simp [fund,sameMove safe aligned]
      rfl
    | openEscrow => simp [perform]
    | _ =>
      cases seen : s.book id with
      | none => simp [perform,seen]
      | some r => simp only [perform,seen,Option.bind_some,close ticks safe sound localBook ctx r seen]
  rfl

def Fits (sc : Asset → Nat) (ops : List (Op n)) :=
  ∀ o ∈ ops, AtScale (sc o.asset) (LedgerScale.amount o.action)

private theorem checkedOps {ops : List (Op n)} (safe : Safe sc l)
    (done : Ledger.run (checked sc auth) l ops = some u) :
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

/-- Every intermediate payment and resulting balance is representable.
For a self-fill there is no output transfer to certify. -/
theorem safeStep (ticks : c.tick = LedgerScale.tick sc) (safe : Safe sc s.ledger)
    (sound : Sound c s) (localBook : Local s)
    (paid : execute .router c ctx s id i = some out) :
    let ops := record c out.state id
    Safe sc out.state.ledger ∧ Fits sc ops ∧ LedgerScale.FitsTrace sc ctx.auth s.ledger ops := by
  rw [← sameExecution ticks safe sound localBook] at paid
  have moves := EscrowJournal.saved (EscrowExecution.refinement paid)
  obtain ⟨last,amounts⟩ := checkedOps (auth := ctx.auth) safe moves
  exact ⟨last,amounts,((LedgerScale.checked_run safe).mp moves).2⟩

/-- All decision bits and the final ledger and book agree even when a
later transfer fails. Precision covers every leg reconstructed from the
accepted positions and the final book, across all attempts. -/
theorem safeRun (ticks : c.tick = LedgerScale.tick sc) (safe : Safe sc s.ledger)
    (sound : Sound c s) (localBook : Local s) (xs : List (Attempt n)) :
    let result := run c s xs
    run c s (xs.map (enforce sc)) = result ∧ Safe sc result.1.ledger ∧
      Fits sc (packets c result.1 (accepted xs result.2)) := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,safe,by simp [Fits,accepted,packets]⟩
  | cons a xs ih =>
    simp only [List.map_cons,enforce,run,sameExecution ticks safe sound localBook]
    cases hit : execute .router c a.ctx s a.id a.call with
    | none =>
      obtain ⟨eq,last,tail⟩ := ih safe sound localBook
      simp only [accepted,eq]
      exact ⟨trivial,last,tail⟩
    | some out =>
      obtain ⟨next,legFits,_⟩ := safeStep ticks safe sound localBook hit
      have nextSound := (Escrow.conservation sound
        (.next (.refl s) (EscrowExecution.refinement hit))).1
      obtain ⟨eq,last,tail⟩ := ih next nextSound (CodeIntentHistory.localStep localBook hit)
      simp only [accepted,eq,packets,List.flatMap_cons,
        CodeIntentHistory.recover hit (CodeIntentHistory.history c out.state xs)]
      refine ⟨trivial,last,fun o mem => ?_⟩
      exact (List.mem_append.mp mem).elim (legFits o) (tail o)

/-- Current custody obligations fit the same asset scale as the ledger.
Only rows with an open claim contribute to the required balance. -/
theorem reserves (ticks : c.tick = LedgerScale.tick sc) (safe : Safe sc s.ledger)
    (sound : Sound c s) (localBook : Local s) (covered : EscrowExecution.Covered c s)
    (coin : Asset) (ids : List Nat) (distinct : ids.Nodup) :
    AtScale (sc coin) (EscrowExecution.reserved s coin ids) := by
  refine LedgerScale.atScale (safe.digits coin) ?_
    (Nat.lt_of_le_of_lt (Nat.le_trans (covered coin ids distinct)
      (LedgerScale.balance_bound safe.backed coin c.custody)) (safe.capacity coin))
  clear distinct
  induction ids with
  | nil => exact Nat.dvd_zero _
  | cons j js ih =>
    simp only [EscrowExecution.reserved,List.map_cons,List.sum_cons] at ih ⊢
    refine Nat.dvd_add ?_ ih
    cases found : s.book j with
    | none => exact Nat.dvd_zero _
    | some r =>
      obtain ⟨_,_,_,_,terms⟩ := localBook j r found
      have valid := sound.2 j r found
      simp only [Valid,terms,ticks] at valid
      obtain ⟨offer,slot,receipt⟩ := r
      cases receipt with
      | some => exact Nat.dvd_zero _
      | none =>
        simp only [EscrowExecution.due,EscrowExecution.units]
        split
        · rename_i same
          subst coin
          exact valid.2.2.2.2.2
        exact Nat.dvd_zero _

open CodeIntentSelect (Registry Consistent cost stored)

def digits (m : Registry) (a : Asset) := (m a).join.getD 28

theorem registry {m : Registry} (ok : Consistent m c) :
    c.tick = LedgerScale.tick (digits m) :=
  funext fun a => (ok a).2.symm

/-- The floor and remainder have a representable coefficient at the
input scale whenever the original amount has one. -/
theorem feeAtScale {amount bps : Nat} (range : bps ≤ 10000) (fits : AtScale (sc a) amount) :
    let fee := Pricing.down (amount * bps) 10000 (LedgerScale.tick sc a)
    AtScale (sc a) fee ∧ AtScale (sc a) (amount - fee) := by
  obtain ⟨aligned,capacity⟩ := (LedgerScale.atScale_iff fits.1).mp fits
  obtain ⟨le,_,cost,net,_⟩ := split amount bps _ (Nat.pow_pos (by decide)) range aligned
  exact ⟨LedgerScale.atScale fits.1 cost (Nat.lt_of_le_of_lt le capacity),
    LedgerScale.atScale fits.1 net (Nat.lt_of_le_of_lt (Nat.sub_le _ _) capacity)⟩

theorem quote {m : Registry} (ok : Consistent m c) (r : Row n)
    (valid : Valid c r.terms r.opened) {output minimum bps nonce : Nat}
    (terms : r.terms.kind = .intent output minimum bps nonce) :
    let tick := c.tick r.terms.asset
    cost m r = (r.terms.amount / tick * bps / 10000) * tick ∧
    r.terms.amount - cost m r + cost m r = r.terms.amount ∧
    tick ∣ cost m r ∧ tick ∣ (r.terms.amount - cost m r) ∧
    cost m r * 10000 ≤ r.terms.amount * bps ∧
    r.terms.amount * bps < (cost m r + tick) * 10000 := by
  simp only [Valid,terms] at valid
  simp only [cost,stored,terms,(ok _).2]
  exact ⟨wholeTicks _ _ _ (c.positive _) valid.2.2.2.2.2,
    (split _ _ _ (c.positive _) valid.2.2.2.1 valid.2.2.2.2.2).2⟩

end SoraSwap.CodeIntentScale
