/- SPDX-License-Identifier: Apache-2.0 -/
import C10VaultRelease

/-! Count all obligations against a custody key together. The same coins
cannot be counted once for each vault sharing the account and asset. -/
namespace VaultReserves
open SoraSwap
open VaultBatch (Registry Notice Paid Ready)
open CodeVaultDirectory (Directory project)
open VaultHistory (Audit)
set_option Elab.async false

variable {n m v : Nat} {c : Registry n m v} {s t z : Directory n m v}
  {r : Notice n m v} {x : MultiSigner.Call n} {d : PostedHistory.Policy n}
  {names : CodeC10VaultBook.Names n v} {db : StatePoint.Store}
  {bs : List (PostedHistory.Batch n)} {rows : List NativeC10Stream.Row}
  {fs : List CodeC10VaultAudit.Frame} {rs : List (Notice n m v)}

def key (c : Registry n m v) (k : Fin v) := ((c.cfg k).underlying,(c.cfg k).custody)

def held (c : Registry n m v) (s : Directory n m v) (k : Fin v) :=
  s.ledger.balance (c.cfg k).underlying (c.cfg k).custody

def due (s : Directory n m v) (j : Fin v) := (s.totals j).assets + (s.totals j).pending

def part (c : Registry n m v) (s : Directory n m v) (k j : Fin v) :=
  if key c k = key c j then due s j else 0

def required (c : Registry n m v) (s : Directory n m v) (k : Fin v) :=
  ((List.finRange v).map (part c s k)).sum

def covered (c : Registry n m v) (s : Directory n m v) :=
  (List.finRange v).all fun k => decide (required c s k ≤ held c s k)

theorem coveredIff : covered c s = true ↔ ∀ k, required c s k ≤ held c s k := by
  simp [covered,List.all_eq_true]

theorem fresh (c : Registry n m v) (l : Ledger.State n) (slot : Nat) :
    covered c (CodeVaultDirectory.initial c.cfg l slot) = true := by
  apply coveredIff.mpr
  intro k
  have zero : ∀ js : List (Fin v),
      (js.map (part c (CodeVaultDirectory.initial c.cfg l slot) k)).sum = 0 := by
    intro js
    induction js with
    | nil => rfl
    | cons j js ih =>
      rw [List.map_cons,List.sum_cons,ih]
      simp [part,due,CodeVaultDirectory.initial]
  rw [required,zero]
  exact Nat.zero_le _

theorem delta (pay : Paid c s t d x r) (k : Fin v) :
    required c t k + part c s k r.vault = required c s k + part c t k r.vault := by
  apply Ledger.sum_change _ _ _ _ _ (List.nodup_finRange v) (List.mem_finRange _)
  intro j ne
  have frame := pay.other j ne
  have assets := congrArg Vault.State.assets frame
  have pending := congrArg Vault.State.pending frame
  simp only [project] at assets pending
  simp only [part,due,assets,pending]

private theorem grows {l u : Ledger.State n} {auth : Ledger.Admit n} {o : Ledger.Op n}
    (run : Ledger.step auth l o = some u) (asset : Ledger.Asset) (actor : Fin n)
    (untouched : asset = o.asset → Ledger.debit actor o.action = 0) :
    l.balance asset actor ≤ u.balance asset actor := by
  by_cases same : asset = o.asset
  · obtain ⟨_,eq⟩ := (Ledger.exact_step run).2.1 actor
    rw [untouched same] at eq
    rw [same]
    omega
  · rw [(Ledger.frame run _ same).2.2]
    exact Nat.le_refl _

private theorem untouched {src dst : Vault.Config n} {a : Fin n} {op : VaultExecution.Call m}
    {e : Vault.Event n m} {l u : Vault.State n m} {auth : Ledger.Admit n}
    (respects : CodeVaultDirectory.Respects src dst a op)
    (record : VaultExecution.Records a op e) (step : Vault.Step src auth l e u) :
    l.ledger.balance dst.underlying dst.custody ≤ u.ledger.balance dst.underlying dst.custody := by
  cases record with
  | deposit =>
    cases step with
    | deposit _ _ _ _ _ _ paid minted =>
      exact Nat.le_trans (grows paid _ _ (fun h => by simp [Ledger.debit,respects.2 h]))
        (grows minted _ _ (fun _ => rfl))
  | request =>
    cases step with
    | request _ _ _ _ _ _ _ _ burned =>
      exact grows burned _ _ (fun h => by simp [Ledger.debit,respects.2 h])
  | claim =>
    cases step with
    | claim _ _ _ _ _ _ _ transfer =>
      exact grows transfer _ _ (fun h => by simp [Ledger.debit,respects h])

theorem foreign (pay : Paid c s t d x r) (k : Fin v) (ne : k ≠ r.vault) :
    held c s k ≤ held c t k := by
  obtain ⟨_,_,_,app⟩ := pay.assigned
  obtain ⟨record,step⟩ := VaultExecution.sound app.executed
  exact untouched (pay.safe k ne) record step


theorem own (pay : Paid c s t d x r) :
    held c s r.vault + due t r.vault ≤ held c t r.vault + due s r.vault := by
  obtain ⟨_,_,_,app⟩ := pay.assigned
  have initial : VaultPosted.Ready (VaultBatch.manager c r.vault r.height) (project s r.vault) :=
    ⟨pay.prior.2 _,by intro j; simp [VaultBatch.manager]⟩
  have growth := (VaultAmounts.amounts initial app).surplus
  have enough := (pay.after.2 r.vault).sound.custody
  simp only [held,due]
  simp only [Vault.surplus,VaultBatch.manager,project] at enough growth
  omega

theorem preserves (pay : Paid c s t d x r) (k : Fin v) :
    held c s k + required c t k ≤ held c t k + required c s k := by
  have moved := delta pay k
  by_cases same : key c k = key c r.vault
  · obtain ⟨asset,custody⟩ := Prod.mk.inj same
    simp only [part,same,↓reduceIte] at moved
    have enough := own pay
    simp only [held,asset,custody] at enough ⊢
    omega
  · have no := foreign pay k (fun h => same (by rw [h]))
    simp only [part,same,↓reduceIte,Nat.add_zero] at moved
    omega

theorem history (audit : Audit names c s db bs rows fs rs z) (k : Fin v) :
    held c s k + required c z k ≤ held c z k + required c s k := by
  induction audit with
  | nil => exact Nat.le_refl _
  | cons row _ ih =>
    obtain ⟨_,_,_,_,entry⟩ := row.settled
    have one := preserves entry.paid k
    omega

theorem funded (audit : Audit names c s db bs rows fs rs z)
    (start : covered c s = true) :
    covered c z = true ∧ ∀ k,
      held c s k - required c s k ≤ held c z k - required c z k := by
  constructor
  · apply coveredIff.mpr
    intro k
    have first := coveredIff.mp start k
    have last := history audit k
    omega
  · intro k
    have last := history audit k
    omega

theorem obligations (ready : Ready c s) (k : Fin v) :
    required c s k = ((List.finRange v).map fun j =>
      if key c k = key c j then (s.totals j).shares + Vault.obligations (project s j) else 0).sum := by
  unfold required
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  have sound := (ready.2 j).sound
  have assets : (s.totals j).assets = (s.totals j).shares := sound.oneToOne
  have pending : (s.totals j).pending = Vault.obligations (project s j) := sound.pending
  simp only [part,due,assets,pending]


/- A starting state can cover each vault considered in isolation while
the common account holds only one of the two units owed. -/
open VaultBatchExamples (shared)
open VaultPostedExamples (unit)
set_option exponentiation.threshold 512

def coins (amount : Nat) : Ledger.State 3 :=
  let supply := fun a => if a = 10 then amount else if a = 20 ∨ a = 30 then unit else 0
  ⟨VaultBatchExamples.opening.policy,supply,
    fun a i => if i = (if a = 10 then 1 else 0) then supply a else 0⟩

def joint (amount : Nat) : Directory 3 1 2 :=
  {CodeVaultDirectory.initial shared.cfg (coins amount) 0 with
    totals := fun k => ⟨unit,unit,0,if (shared.cfg k).asynchronous then 1 else 0⟩}

theorem backed (amount : Nat) : Ledger.Backed (coins amount) := by
  intro a
  rw [show List.finRange 3 = [0,1,2] by decide +kernel]
  by_cases h : a = 10 <;> simp [coins,h]

set_option maxRecDepth 16384 in
theorem sharedExample :
    Ready shared (joint unit) ∧ covered shared (joint unit) = false ∧
    required shared (joint unit) 0 = 2 * unit ∧ covered shared (joint (2 * unit)) = true := by
  refine ⟨⟨CodeVaultDirectory.initial_valid shared.cfg (coins unit) 0,?_⟩,by decide +kernel⟩
  intro k
  have cases2 : k = 0 ∨ k = 1 := by omega
  rcases cases2 with rfl|rfl <;>
    refine ⟨⟨backed _,rfl,rfl,?_,rfl,?_,?_⟩,?_⟩
  all_goals first
    | decide +kernel
    | intro i r impossible; contradiction
    | intro _; decide +kernel

open Lean in
run_elab do
  for name in #[`VaultReserves.coveredIff,
      `VaultReserves.fresh,
      `VaultReserves.delta,
      `VaultReserves.foreign,
      `VaultReserves.own,
      `VaultReserves.preserves,
      `VaultReserves.history,
      `VaultReserves.funded,
      `VaultReserves.obligations,
      `VaultReserves.backed,
      `VaultReserves.sharedExample] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end VaultReserves

