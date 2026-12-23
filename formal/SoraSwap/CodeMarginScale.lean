/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginHistory
import SoraSwap.LedgerScale

/-! Collateral and all actual ledger payments fit the registered
asset's scale. Exposure, consent and penalties need no asset-grid
alignment. Limiting these would change the set of accepted calls. -/
namespace SoraSwap.CodeMarginScale
open MarginExecution (Config State Sound counted outstanding Owners)
open MarginExecution.Projection (valid initial)
open CodeMarginHistory (Attempt run commit journal payment packet posted Precise free)
open Ledger (Op Asset Admit)
open LedgerScale (Safe tick checked AtScale)

variable {n m : Nat} {sc : Asset → Nat} {s : State n m} {c : Config n}
  {a : Attempt n m} {xs : List (Attempt n m)}

def enforce (sc : Asset → Nat) (a : Attempt n m) :=
  {a with auth := checked sc a.auth}

def Fits (sc : Asset → Nat) (ops : List (Op n)) :=
  ∀ o ∈ ops, AtScale (sc o.asset) (LedgerScale.amount o.action)

theorem enforced (unit : c.tick = tick sc c.asset) (a : Attempt n m) :
    Precise c (enforce sc a) := by
  intro l src dst q grant
  rw [unit]
  exact Nat.dvd_of_mod_eq_zero (of_decide_eq_true (Bool.and_eq_true_iff.mp grant).2).1

theorem transfers (c : Config n) (s : State n m) (a : Attempt n m) :
    posted c s a = [] ∨ ∃ src dst q, 0 < q ∧ posted c s a = [⟨c.asset,.transfer src dst q⟩] := by
  unfold posted packet
  split
  · cases a.method with
    | penalty => exact .inl rfl
    | account call =>
      simp only
      cases MarginExecution.Projection.prepare c s.penalty a.actor (s.account a.id) call with
      | none => exact .inl rfl
      | some u =>
        simp only [Option.map_some,Option.getD_some,payment]
        split
        · exact .inr ⟨_,_,_,by assumption,rfl⟩
        · exact .inl rfl
  · exact .inl rfl

theorem safeStep (unit : c.tick = tick sc c.asset) (safe : Safe sc s.ledger)
    (policy : Precise c a) :
    Safe sc (commit c s a).ledger ∧ Fits sc (posted c s a) := by
  have hit := CodeMarginHistory.admitted c s a
  rcases transfers c s a with silent | ⟨src,dst,q,_,ops⟩
  · rw [silent,Ledger.run] at hit
    rw [silent,← Option.some.inj hit]
    exact ⟨safe,by simp [Fits]⟩
  rw [ops,Ledger.run] at hit
  obtain ⟨l,ran,next⟩ := Option.bind_eq_some_iff.mp hit
  have aligned : LedgerScale.Aligned sc ⟨c.asset,Ledger.Action.transfer src dst q⟩ := by
    have exactAmount := policy _ _ _ _ (Ledger.exact_step ran).1
    rw [unit] at exactAmount
    exact exactAmount
  have budget : LedgerScale.Budget sc s.ledger [⟨c.asset,.transfer src dst q⟩] := by
    constructor
    · simpa using aligned
    intro b
    simpa [LedgerScale.gross,Ledger.issued] using safe.capacity b
  rw [Ledger.run] at next
  rw [ops,← Option.some.inj next]
  exact ⟨LedgerScale.preserve safe aligned (safe.capacity _) ran,
    by simpa [Fits] using LedgerScale.op_fits safe budget ran⟩

theorem safeRun (unit : c.tick = tick sc c.asset) (safe : Safe sc s.ledger)
    (policy : ∀ a ∈ xs, Precise c a) :
    Safe sc (run c s xs).1.ledger ∧ Fits sc (journal c s xs) := by
  induction xs generalizing s with
  | nil => exact ⟨safe,by simp [Fits,journal]⟩
  | cons a xs ih =>
    obtain ⟨next,fit⟩ := safeStep unit safe (policy a (by simp))
    obtain ⟨last,rest⟩ := ih next (fun x mem => policy x (List.mem_cons_of_mem a mem))
    refine ⟨last,fun o h => ?_⟩
    rw [journal] at h
    exact (List.mem_append.mp h).elim (fit o) (rest o)

theorem quantities (unit : c.tick = tick sc c.asset) (safe : Safe sc s.ledger)
    (sound : Sound c s) :
    AtScale (sc c.asset) (outstanding s.account) ∧ AtScale (sc c.asset) (free c s) ∧
      ∀ i, AtScale (sc c.asset) (counted (s.account i)) := by
  have grid (i : Fin m) : tick sc c.asset ∣ counted (s.account i) := by
    cases h : s.account i with
    | none => exact Nat.dvd_zero _
    | some r => rw [← unit]; exact (sound.positions _ _ h).aligned
  have aligned : tick sc c.asset ∣ outstanding s.account := by
    unfold outstanding
    induction List.finRange m with
    | nil => exact Nat.dvd_zero _
    | cons i xs ih => exact Nat.dvd_add (grid i) ih
  have bound := Nat.lt_of_le_of_lt (LedgerScale.balance_bound safe.backed c.asset c.vault)
    (safe.capacity c.asset)
  have held := Nat.lt_of_le_of_lt sound.custody bound
  refine ⟨LedgerScale.atScale (safe.digits _) aligned held,
    LedgerScale.atScale (safe.digits _) (Nat.dvd_sub (safe.balance c.asset c.vault) aligned)
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) bound),fun i => ?_⟩
  have mem : counted (s.account i) ∈ (List.finRange m).map (fun j => counted (s.account j)) :=
    List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
  obtain ⟨l,r,eq⟩ := List.append_of_mem mem
  apply LedgerScale.atScale (safe.digits c.asset) (grid i)
  rw [outstanding,eq,List.sum_append,List.sum_cons] at held
  omega

theorem checkedRun (cfg : valid c) (unit : c.tick = tick sc c.asset)
    (safe : Safe sc s.ledger) (sound : Sound c s) (xs : List (Attempt n m)) :
    let actions := xs.map (enforce sc)
    let t := (run c s actions).1
    Sound c t ∧ Safe sc t.ledger ∧ t.ledger.supply = s.ledger.supply ∧ Owners s t ∧
      Fits sc (journal c s actions) ∧ AtScale (sc c.asset) (outstanding t.account) ∧
      AtScale (sc c.asset) (free c t) ∧ ∀ i, AtScale (sc c.asset) (counted (t.account i)) := by
  have passed : ∀ a ∈ xs.map (enforce sc), Precise c a := by
    intro a mem
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
    exact enforced unit b
  obtain ⟨validEnd,supply,owners⟩ := CodeMarginHistory.accounting cfg sound passed
  obtain ⟨last,fit⟩ := safeRun unit safe passed
  exact ⟨validEnd,last,supply,owners,fit,quantities unit last validEnd⟩

theorem started {l : Ledger.State n} (cfg : valid c) (unit : c.tick = tick sc c.asset)
    (safe : Safe sc l) (xs : List (Attempt n m)) :
    let actions := xs.map (enforce sc)
    let t := (run c (initial l) actions).1
    Sound c t ∧ Safe sc t.ledger ∧ t.ledger.supply = l.supply ∧
      Fits sc (journal c (initial l) actions) ∧
      t.ledger.balance c.asset c.vault = outstanding t.account + l.balance c.asset c.vault +
        CodeMarginHistory.released c (initial l) actions := by
  have sound := MarginExecution.started c m l safe.backed
  obtain ⟨validEnd,last,supply,_,fit,_⟩ := checkedRun cfg unit safe sound xs
  have zero : outstanding (initial (m := m) l).account = 0 := by
    unfold outstanding
    induction List.finRange m with
    | nil => rfl
    | cons i xs ih => exact (Nat.zero_add _).trans ih
  have passed : ∀ a ∈ xs.map (enforce sc), Precise c a := by
    intro a mem
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
    exact enforced unit b
  have cash := CodeMarginHistory.custody cfg sound passed
  rw [free,zero,Nat.sub_zero] at cash
  exact ⟨validEnd,last,supply,fit,cash⟩

end SoraSwap.CodeMarginScale
