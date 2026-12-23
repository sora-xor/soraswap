/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ExactPips
import SoraSwap.RangeGovernor
import SoraSwap.CodePoolInverseEval
import SoraSwap.CodeBinPrice

/-! The three integer slots controlling the two exact divisions in dlmm_pool.
Within one initialized pool, project a committed configuration change to
`configure`, a governor tick to its eligibility bit, and every other call
(including an aborted transaction) to `keep`. Check signed inputs before
conversion. A cap takes effect on a due tick, never on configuration. -/
namespace SoraSwap.FeeHistory

structure Slots where
  fee : Int
  cap : Int
  step : Int
  deriving DecidableEq

def validFee (v : Int) := 0 ≤ v ∧ v < 1_000_000
def validStep (s : Int) := 0 < s ∧ s ≤ 100_000
def Valid (s : Slots) := validFee s.fee ∧ validFee s.cap ∧ validStep s.step

def start (fee step : Int) : Option Slots :=
  if 0 ≤ fee ∧ fee < 1_000_000 ∧ 0 < step ∧ step ≤ 100_000 then
    some ⟨fee,fee,step⟩
  else none

inductive Action where
  | configure (cap : Int)
  | tick (due : Bool)
  | keep
  deriving DecidableEq

def advance (s : Slots) : Action → Slots
  | .configure cap => if 0 ≤ cap ∧ cap < 1_000_000 then {s with cap} else s
  | .tick due => if due && decide (s.fee > s.cap) then {s with fee := s.cap} else s
  | .keep => s

def run (s : Slots) (xs : List Action) := xs.foldl advance s

variable {s : Slots} {fee step v : Int} {xs ys : List Action}

theorem initialized : start fee step = some s ↔
    validFee fee ∧ validStep step ∧ s = ⟨fee,fee,step⟩ := by
  simp only [start,validFee,validStep]
  split <;> simp_all <;> grind

theorem rejected (bad : ¬ validFee v) : advance s (.configure v) = s := by
  unfold validFee at bad
  simp [advance,bad]

theorem configured (h : validFee v) :
    advance s (.configure v) = ⟨s.fee,v,s.step⟩ := by
  unfold validFee at h
  simp [advance,h]

theorem clamp : advance s (.tick true) = ⟨min s.fee s.cap,s.cap,s.step⟩ := by
  cases s
  simp [advance,Int.min_def]
  grind

theorem governor (g : RangeGovernor.State) (c : RangeGovernor.Config) (now : Nat)
    (feeSlot : s.fee = ↑g.fee) (capSlot : s.cap = ↑c.maxFee) :
    (advance s (.tick (c.enabled && decide (g.due ≤ now)))).fee =
      ↑(RangeGovernor.Projection.run c now g).fee := by
  cases h : c.enabled
  · simp [advance,RangeGovernor.Projection.run,h,feeSlot]
  by_cases live : g.due ≤ now
  · have skip : ¬(0 < g.due ∧ now < g.due) := by omega
    simp [advance,RangeGovernor.Projection.run,h,live,skip,feeSlot,capSlot]
    split <;> simp_all
  · have skip : 0 < g.due ∧ now < g.due := by omega
    simp [advance,RangeGovernor.Projection.run,h,live,skip,feeSlot]

theorem preserved (h : Valid s) (a : Action) :
    Valid (advance s a) ∧ (advance s a).fee ≤ s.fee ∧ (advance s a).step = s.step := by
  cases a <;> simp only [advance,Valid,validFee,validStep] at *
  all_goals (try split) <;> simp_all <;> omega

theorem append : run s (xs ++ ys) = run (run s xs) ys := by
  exact List.foldl_append

theorem history (h : Valid s) (acts : List Action) :
    Valid (run s acts) ∧ (run s acts).fee ≤ s.fee ∧ (run s acts).step = s.step := by
  induction acts generalizing s with
  | nil => exact ⟨h,Int.le_refl _,rfl⟩
  | cons a rest ih =>
    obtain ⟨ok,le,eq⟩ := preserved h a
    obtain ⟨final,le',eq'⟩ := ih ok
    exact ⟨final,Int.le_trans le' le,eq'.trans eq⟩

def Origin (s : Slots) (acts : List Action) (value : Int) :=
  value = s.fee ∨ value = s.cap ∨ .configure value ∈ acts

theorem source (a : Action) :
    Origin s [a] (advance s a).fee ∧ Origin s [a] (advance s a).cap := by
  cases a <;> simp only [advance,Origin]
  all_goals (try split) <;> simp

theorem provenance (acts : List Action) :
    Origin s acts (run s acts).fee ∧ Origin s acts (run s acts).cap := by
  induction acts generalizing s with
  | nil => simp [run,Origin]
  | cons a rest ih =>
    obtain ⟨feeSource,capSource⟩ := source (s := s) a
    have lift : ∀ v, Origin (advance s a) rest v → Origin s (a :: rest) v := by
      simp only [Origin,List.mem_cons] at *
      grind
    exact ⟨lift _ (ih (s := advance s a)).1, lift _ (ih (s := advance s a)).2⟩

theorem reached (init : start fee step = some s) (acts : List Action) :
    Valid (run s acts) ∧ (run s acts).step = step ∧ (run s acts).fee ≤ fee ∧
    ((run s acts).fee = fee ∨ .configure (run s acts).fee ∈ acts) ∧
    ((run s acts).cap = fee ∨ .configure (run s acts).cap ∈ acts) := by
  obtain ⟨hf,hs,rfl⟩ := initialized.mp init
  obtain ⟨ok,le,eq⟩ := history (s := ⟨fee,fee,step⟩) ⟨hf,hf,hs⟩ acts
  exact ⟨ok,eq,le,by simpa [Origin] using provenance (s := ⟨fee,fee,step⟩) acts⟩

theorem monotone (init : start fee step = some s) (before after : List Action) :
    (run s (before ++ after)).fee ≤ (run s before).fee := by
  rw [append]
  exact (history (reached init before).1 after).2.1

/-- The other swap parameters are independent of the two divisions. -/
structure Parameters where
  baseInput : Bool
  baseScale : Option (Fin 29)
  quoteScale : Option (Fin 29)
  minBase : Nat
  minQuote : Nat
  liquidityCap : Nat

def config (p : Parameters) (h : Valid s) : SwapArithmetic.Config :=
  ⟨p.baseInput,p.baseScale,p.quoteScale,p.minBase,p.minQuote,p.liquidityCap,
    s.fee.toNat,by
      have := h.1.2
      omega⟩

open SwapArithmetic.Projection (multiplier adjusted unit)
open ExactPips (Exact)

theorem ratios (init : start fee step = some s) (acts : List Action) (p : Parameters) :
    let slots := run s acts
    let c := config p (reached init acts).1
    ↑c.fee = slots.fee ∧ ↑slots.step.toNat = step ∧
    Exact (1_000_000 - c.fee) (multiplier c) ∧
    0 < multiplier c ∧ multiplier c ≤ unit ∧
    Exact (1_000_000 + slots.step.toNat) (BinPrice.factor slots.step.toNat) := by
  obtain ⟨ok,eq,_⟩ := reached init acts
  have lo := ok.1.1
  have stepLo := ok.2.2.1
  have stepHi := ok.2.2.2
  exact ⟨Int.toNat_of_nonneg lo,by omega, ExactPips.fee_multiplier _,
    (SwapArithmetic.exact_multiplier _).2.1,(SwapArithmetic.exact_multiplier _).2.2,
    ExactPips.bin_factor (by omega)⟩

theorem extracted (init : start fee step = some s) (acts : List Action) (p : Parameters)
    {file : CodeImage.File} (ok : CodePoolInverse.Checked file)
    (id : Int) (frame : CodeBinPrice.Frame) (gross : Nat) :
    let slots := run s acts
    let c := config p (reached init acts).1
    CodePoolInverse.feeCall file 3025 [slots.fee.toNat] = some (multiplier c) ∧
    CodePoolInverse.dispatch file 2991 [gross,slots.fee.toNat] = some (adjusted c gross) ∧
    CodeBinPrice.ratio.eval id slots.step frame = some (BinPrice.factor step.toNat) := by
  obtain ⟨valid,eq,_⟩ := reached init acts
  refine ⟨CodePoolInverse.fee ok (config p valid),
    CodePoolInverse.net ok (config p valid) gross,?_⟩
  rw [CodeBinPrice.initialFactor _ _ _ valid.2.2.1,eq]

/-- At scale 28 the floor on the net input charges the complementary
fee rounded up. This does not assert settlement at an asset's coarser scale. -/
theorem splitGross (c : SwapArithmetic.Config) (gross : Nat) :
    adjusted c gross + (gross * c.fee + 999_999) / 1_000_000 = gross := by
  have upper := Nat.mul_le_mul_left gross (Nat.le_of_lt c.valid)
  have eq : adjusted c gross = gross * (1_000_000 - c.fee) / 1_000_000 := by
    unfold adjusted multiplier
    rw [← Nat.mul_assoc]
    exact Nat.mul_div_mul_right _ 1_000_000 (by decide : 0 < 10 ^ 22)
  rw [eq,Nat.mul_sub]
  omega

theorem charge (init : start fee step = some s) (acts : List Action) (p : Parameters)
    {file : CodeImage.File} (ok : CodePoolInverse.Checked file) (gross : Nat) :
    let rate := (run s acts).fee.toNat
    let net := adjusted (config p (reached init acts).1) gross
    0 < 1_000_000 - rate ∧ CodePoolInverse.dispatch file 2991 [gross,rate] = some net ∧
    net + (gross * rate + 999_999) / 1_000_000 = gross := by
  let c := config p (reached init acts).1
  exact ⟨Nat.sub_pos_of_lt c.valid,CodePoolInverse.net ok c gross,splitGross c gross⟩

end SoraSwap.FeeHistory
