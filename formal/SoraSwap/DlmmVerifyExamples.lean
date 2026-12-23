/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmPaymentExamples
import SoraSwap.DlmmVerify
import SoraSwap.DlmmExposure

/-! Replay the seed, direct swap and withdrawal using explicit numeric
replies. The rejected invocation contributes no batch or receipt. -/
namespace SoraSwap.DlmmVerifyExamples
open LiquidityPostedExamples (unit manager policy opening start fund swap pay funded traded paid
  history rollback)
open DlmmPaymentExamples (issuance execution withdrawal bills settled)
open DlmmVerify (Observation agrees one scan)
open DlmmSeries (Chain principal)
open PostedHistory (batch posted)
open FundingLedger (change)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512

def deposit : Observation 3 :=
  ⟨policy,batch fund,"dlmm.dlmm_pool.seed_bin","dlmm.dlmm_pool",6 * unit⟩

def trade : Observation 3 :=
  ⟨policy,batch swap,"dlmm.dlmm_pool.swap_exact_in","dlmm.dlmm_pool",2 * unit⟩

def payout : Observation 3 :=
  ⟨policy,batch pay,"dlmm.dlmm_pool.remove_position_liquidity","dlmm.dlmm_pool",525 * 10^26⟩

def observations := [deposit,trade,payout]
def notices := [issuance,execution,withdrawal]

theorem matchesHistory (p : SignerTimeline.Population) :
    observations.map Observation.posted = posted opening (history p) := by
  rw [(rollback p).2.2.2]
  rfl

theorem checks :
    one manager start deposit = some (funded,issuance) ∧
    one manager funded trade = some (traded,execution) ∧
    one manager traded payout = some (paid,withdrawal) :=
  ⟨DlmmVerify.exact.mpr ⟨bills.1,rfl,rfl,rfl⟩,
   DlmmVerify.exact.mpr ⟨bills.2.1,rfl,rfl,rfl⟩,
   DlmmVerify.exact.mpr ⟨bills.2.2,rfl,rfl,rfl⟩⟩

theorem verified :
    scan manager start observations = some (paid,notices) := by
  simp only [observations,scan,checks.1,checks.2.1,checks.2.2,Option.bind_eq_bind,
    Option.bind_some]
  rfl

private theorem failedTail {n : Nat} {c : LiquidityPosted.Manager n}
    {s t : LiquidityPosted.State n} {o : Observation n} {os : List (Observation n)}
    {r : DlmmReturn.Notice n} (hit : one c s o = some (t,r))
    (stop : scan c t os = none) : scan c s (o :: os) = none := by
  rw [scan,hit]
  simp only [Option.bind_eq_bind,Option.bind_some,stop,Option.bind_none]

/-- A single mismatched swap field invalidates the whole scan, including
the successful deposit before the swap. -/
theorem rejects (root owner : String) (value : Nat)
    (wrong : root ≠ "dlmm.dlmm_pool.swap_exact_in" ∨ owner ≠ "dlmm.dlmm_pool" ∨ value ≠ 2 * unit) :
    scan manager start [deposit,{trade with root,owner,result := value},payout] = none := by
  let o := {trade with root,owner,result := value}
  have bad : ¬ agrees o execution := by
    rintro ⟨a,b,c⟩
    rcases wrong with h | h | h
    · exact h a
    · exact h b
    · exact h c
  have stop : scan manager funded [o,payout] = none := DlmmVerify.mismatch bills.2.1 bad
  exact failedTail checks.1 stop

theorem invalid :
    scan manager start [deposit,{trade with result := 2 * unit - 1},payout] = none ∧
    scan manager start [deposit,{trade with owner := "dlmm.dlmm_router"},payout] = none ∧
    scan manager start [deposit,{trade with root := "dlmm.dlmm_pool.seed_bin"},payout] = none :=
  ⟨rejects _ _ _ (.inr (.inr (by decide +kernel))),
   rejects _ _ _ (.inr (.inl (by decide +kernel))),
   rejects _ _ _ (.inl (by decide +kernel))⟩

/-- Reporting only the last transfer of the two-asset removal discards
both prior receipts as well. -/
theorem undercount :
    scan manager start [deposit,trade,{payout with result := 4 * unit}] = none := by
  apply failedTail checks.1
  apply failedTail checks.2.1
  apply DlmmVerify.mismatch bills.2.2
  intro h
  exact (by decide +kernel : 4 * unit ≠ 525 * 10^26) h.2.2

theorem chain (p : SignerTimeline.Population) :
    Chain manager start (posted opening (history p)) notices paid := by
  rw [(rollback p).2.2.2]
  exact .cons settled.1 (by decide +kernel) (.cons settled.2.1 (by decide +kernel)
    (.cons settled.2.2 (by decide +kernel) (.nil settled.2.2.after)))

theorem certified (p : SignerTimeline.Population) :
    DlmmExposure.Certified manager start paid (posted opening (history p)) notices :=
  DlmmExposure.certified (chain p)

/-- Each balance returns to its opening amount, yet both gross debit
and gross credit are positive for each asset. -/
theorem noncancellation (p : SignerTimeline.Population) :
    let ops := principal (posted opening (history p))
    let base := change (.balance 10 (0 : Fin 3))
    let quote := change (.balance 11 (0 : Fin 3))
    paid.ledger.balance 10 0 = opening.balance 10 0 ∧
    FundingPlan.paid base ops = 125 * 10^26 ∧
    FundingPlan.received base ops = 125 * 10^26 ∧
    paid.ledger.balance 11 0 = opening.balance 11 0 ∧
    FundingPlan.paid quote ops = 6 * unit ∧
    FundingPlan.received quote ops = 6 * unit := by
  rw [(rollback p).2.2.2]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end SoraSwap.DlmmVerifyExamples
