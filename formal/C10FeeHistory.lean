/- SPDX-License-Identifier: Apache-2.0 -/
import C10Authority
import SoraSwap.FeeHistory
import SoraSwap.DlmmExecutionBounds

/-! Link a supplied history of the three fee and step slots to the
compiled pool's swap and the actual change in the touched fee pots.
The venue snapshot must agree with the projected current fee. -/
namespace PoolFeeHistory

open SoraSwap
open FeeHistory (Slots Action start run)
open CodeC10Policy (Loaded)
open CodeC10PoolSwap (commit transfers updated cursor)
open SwapExecution (Pool Report posted fees deposits Write)
open SwapFees (Inventory pot claims residual)
open DlmmExecutionBounds (gross count)
set_option Elab.async false

variable {fee step : Int} {s : Slots} {acts : List Action}
    {p : Pool} {x : Loaded} {q m used paid : Nat} {full : Bool}
    {n b : Nat} {v : SwapIntent.Venue n} {i : Fin n}
    {e : CodeQuoteEval.Inputs} {stock : Inventory} {auth : Ledger.Admit n}
    {l next : Ledger.State n}

structure Accrued (p : Pool) (q used rate : Nat) (before after : Inventory) : Prop where
  records : posted p q = (SwapExecution.fills p q).map (SwapExecution.fromFill p)
  charges : ∀ f, (SwapExecution.fromFill p f).fee = IndexedSwap.charge p.book f
  total : fees p q = ((SwapExecution.fills p q).map (IndexedSwap.charge p.book)).sum
  ceiling : ∀ f, IndexedSwap.charge p.book f = Pricing.up (gross p f * rate) 1_000_000
  size : 0 < count p q ∧ count p q ≤ 64
  lower : Pricing.up (used * rate) 1_000_000 ≤ fees p q
  upper : fees p q < Pricing.up (used * rate) 1_000_000 + count p q
  free : fees p q = 0 ↔ rate = 0
  net : deposits p q + fees p q = used
  credit : pot p.cfg.baseInput after (posted p q) =
    pot p.cfg.baseInput before (posted p q) + fees p q
  unchanged : pot (!p.cfg.baseInput) after (posted p q) =
    pot (!p.cfg.baseInput) before (posted p q)
  precise : claims p.cfg.baseInput after (posted p q) + residual p.cfg.baseInput before (posted p q) =
    claims p.cfg.baseInput before (posted p q) + fees p q * BinFees.scale
  untouched : ∀ k, k ∉ (posted p q).map Write.key → after k = before k

theorem accrued (report : Report p q m used paid full) (linked : SwapFees.Linked p stock) :
    Accrued p q used p.cfg.fee stock (updated p q stock) := by
  obtain ⟨lo,hi,zero⟩ := DlmmExecutionBounds.totalFees report
  obtain ⟨_,same,_,potIn,potOut,equity⟩ := SwapFees.distribution linked report
  have total := (SwapExecution.totals report.records report.updates).2.2
  exact ⟨report.records,SwapExecution.recorded_fee p,total,DlmmExecutionBounds.fee p,
    DlmmExecutionBounds.size report,lo,hi,zero,report.split,
    potIn,potOut,equity,same⟩

theorem settlement (mem : x ∈ compiled) (pool : x.file.owner = CodePoolABI.owner)
    (init : start fee step = some s)
    (live : (run s acts).fee = ↑v.pool.cfg.fee)
    (snap : CodePoolExecution.Snapshot v e i) (region : FillHeap.Allocated b)
    (linked : SwapFees.Linked v.pool stock) (old : FillHeap.Heap) (r : FillReader.Reg)
    (trade : SwapExecution.execute v.pool q m full = some (used,paid))
    (sent : Ledger.run auth l (transfers v i used paid) = some next) :
    let rate := (run s acts).fee.toNat
    commit x.file e v b q m full old r stock auth l =
      (next,cursor v.pool q,updated v.pool q stock) ∧
    Report v.pool q m used paid full ∧
    rate ≤ fee.toNat ∧ (rate = fee.toNat ∨ .configure (Int.ofNat rate) ∈ acts) ∧
    Accrued v.pool q used rate stock (updated v.pool q stock) ∧
    next.balance v.input i + used = l.balance v.input i ∧
    next.balance v.input v.vault = l.balance v.input v.vault + used ∧
    next.balance v.output i = l.balance v.output i + paid ∧
    next.balance v.output v.vault + paid = l.balance v.output v.vault ∧
    (∀ asset, next.supply asset = l.supply asset) ∧
    ∀ asset, asset ≠ v.input → asset ≠ v.output → next.balance asset = l.balance asset := by
  obtain ⟨post,rep,debit,input,output,credit,supply,others⟩ :=
    poolSettlement mem pool snap region linked old r trade sent
  obtain ⟨_,_,bound,origin,_⟩ := FeeHistory.reached init acts
  rw [rep.split] at input
  rw [rep.paidOut] at output
  rw [live] at origin bound
  simp only [live,Int.toNat_natCast]
  refine ⟨post,rep,by omega,?_,
    accrued rep linked,debit,input,credit,output,supply,others⟩
  rcases origin with h|h
  · exact .inl (by omega)
  · exact .inr h

/-- In the worst case, rounding per touched bin costs an additional
63 units at scale 28 compared with charging once at the initial fee. -/
theorem potBound (init : start fee step = some s) (live : (run s acts).fee = ↑p.cfg.fee)
    (report : Report p q m used paid full) (linked : SwapFees.Linked p stock) :
    let total := fun rows => pot p.cfg.baseInput rows (posted p q)
    let after := total (updated p q stock)
    after ≤ total stock + Pricing.up (used * fee.toNat) 1_000_000 + 63 ∧
    (after = total stock ↔ (run s acts).fee = 0) := by
  have bound := (FeeHistory.reached init acts).2.2.1
  rw [live] at bound
  have le : used * p.cfg.fee ≤ used * fee.toNat := Nat.mul_le_mul_left _ (by omega)
  have monotone : Pricing.up (used * p.cfg.fee) 1_000_000 ≤
      Pricing.up (used * fee.toNat) 1_000_000 := by
    rw [Pricing.ceil_iff _ _ _ (by decide)]
    exact Nat.le_trans le ((Pricing.ceil_iff _ _ _ (by decide)).mp (Nat.le_refl _))
  have h := accrued report linked
  dsimp only
  rw [h.credit,live]
  have cap := h.size.2
  have upper := h.upper
  have free := h.free
  omega

theorem arithmetic (mem : x ∈ compiled) (pool : x.file.owner = CodePoolABI.owner)
    (init : start fee step = some s) (history : List Action) (params : FeeHistory.Parameters)
    (bin : SwapArithmetic.Snapshot) (limit payable amount : Nat) :
    let c := FeeHistory.config params (FeeHistory.reached init history).1
    let rate := (run s history).fee.toNat
    let net := SwapArithmetic.Projection.adjusted c amount
    CodePoolInverse.runFill x.file c bin limit payable =
      some (SwapArithmetic.Projection.fill c bin limit payable) ∧
    0 < 1_000_000 - rate ∧ CodePoolInverse.dispatch x.file 2991 [amount,rate] = some net ∧
    net + (amount * rate + 999_999) / 1_000_000 = amount := by
  have table := CodePoolInverse.checked (poolImage.all x mem pool).arithmetic
  exact ⟨poolArithmetic mem pool _ bin limit payable,FeeHistory.charge init history params table amount⟩

open Lean in
run_elab do
  for name in #[`PoolFeeHistory.accrued,
      `PoolFeeHistory.settlement,
      `PoolFeeHistory.potBound,
      `PoolFeeHistory.arithmetic] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end PoolFeeHistory
