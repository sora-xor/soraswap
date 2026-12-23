/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBinCursor
import SoraSwap.CodeBinAccumulator
import SoraSwap.CodeBinReplay

/-!
Source projection of the forward swap_plan loop. Follow the actual
cursor without constructing a list of candidates or replaying visits
when computing fills. Check the input invariant, cache membership,
debit and fill-array bound. A sentinel at entry rejects. A sentinel
after any visit ends the loop. Each impact check uses the opening price.
-/
namespace SoraSwap.CodeBinForward
open CodeBinCursor (cursor direct Reach)
open CodeBinWalk (Trace stop model)
open CodeBinAccumulator (Within push join)
open SwapArithmetic.Projection (inputTick offer)
open SwapExecution (Pool scan keys)

def outside (p : Pool) (k : Int) :=
  decide (200000 < (BinCache.orient p.cfg.baseInput k).natAbs)

def loop (p : Pool) (amount : Nat) : Nat → Int → Trace → Option Trace
  | 0,_,s => some s
  | fuel+1,k,s =>
    if s.visits.length ≥ p.limit ∨ outside p k then some s
    else if s.plan.remaining > amount ∨ k ∉ p.ids then none
    else if !p.allowed k then some s
    else
      let (gross,paid) := offer p.cfg (p.read k) s.plan.remaining
      let next := push p s k gross paid
      if s.plan.remaining < gross ∨ 64 < next.changes.length then none
      else if next.plan.remaining = 0 ∨ paid < RouteBinQuote.payable p.cfg (p.read k) then
        some next
      else loop p amount fuel (p.step k) next

def simulate (p : Pool) (amount : Nat) : Option Trace :=
  if 0 < amount ∧ Pricing.down amount 1 (inputTick p.cfg) = amount ∧ !outside p (cursor p) then
    loop p amount 64 (cursor p) (stop amount)
  else none

def close (amount minimum : Nat) (full : Bool) (t : Trace) : Option (Nat × Nat) := do
  let used := amount - t.plan.remaining
  guard (0 < used)
  if full then guard (used = amount)
  guard (minimum ≤ t.plan.output)
  return (used,t.plan.output)

def run (p : Pool) (amount minimum : Nat) (full : Bool) :=
  (simulate p amount).bind (close amount minimum full)

variable {p : Pool} {amount : Nat} {s : Trace} {k : Int}
  {f : CodeImage.File} {e : CodeBinEval.Host} {step : Int}

theorem sentinel (p : Pool) : outside p BinIndex.last = true := by
  unfold outside BinCache.orient
  split <;> decide

theorem stopped (s : Trace) :
    some s = some (join s (model p [] s.plan.remaining)) := by
  rw [CodeBinWalk.empty,CodeBinAccumulator.endState]

theorem iteration (valid : BinIndex.Valid p.ids p.active p.step)
    (fuel budget : Nat) (ok : Within p amount s) (live : Reach p k)
    (visits : s.visits.length + budget = p.limit) (enough : budget ≤ fuel) :
    loop p amount fuel k s =
      some (join s (model p (scan p budget (direct p fuel k) s.plan.remaining)
        s.plan.remaining)) := by
  induction fuel generalizing k s budget with
  | zero =>
    have zero : budget = 0 := by omega
    rw [zero,loop,scan,← stopped]
  | succ fuel ih =>
    cases budget with
    | zero =>
      have hit : s.visits.length ≥ p.limit := by omega
      simp only [loop,hit,true_or,ite_true,scan]
      exact stopped _
    | succ budget =>
      have more : s.visits.length < p.limit := by omega
      by_cases endIndex : k = BinIndex.last
      · subst k
        rw [loop,(CodeBinCursor.empty p fuel _).mpr rfl,sentinel]
        simp only [or_true,ite_true,scan]
        exact stopped _
      obtain ⟨mem,next,range⟩ := CodeBinCursor.step valid live endIndex
      have inside : outside p k = false := decide_eq_false (Nat.not_lt_of_ge range)
      rw [loop,CodeBinCursor.cons p fuel endIndex]
      simp only [Nat.not_le_of_lt more,inside,Bool.false_eq_true,false_or,ite_false,
        Nat.not_lt_of_ge ok.remaining,mem,not_true_eq_false]
      by_cases allowed : p.allowed k = true
      · obtain ⟨gross,paid,pair⟩ : ∃ g r, offer p.cfg (p.read k) s.plan.remaining = (g,r) :=
          ⟨_,_,rfl⟩
        have debit := CodeBinAccumulator.limit p k s.plan.remaining
        rw [pair] at debit
        obtain ⟨bounds,space⟩ := CodeBinAccumulator.bounded ok more k gross paid
        rw [CodeBinWalk.scanned _ _ _ _ _ _ _ allowed pair,CodeBinWalk.cons _ _ _ _ _ _ pair,
          ← CodeBinAccumulator.combined]
        simp only [allowed,Bool.not_true,Bool.false_eq_true,ite_false,pair,Nat.not_lt_of_ge debit,
          Nat.not_lt_of_ge space,false_or,← CodeBinAccumulator.balance p k gross paid s,
          CodeBinWalk.done,
          decide_eq_true_eq]
        split
        · exact stopped _
        · apply ih budget bounds next
          · rw [CodeBinAccumulator.counted]
            omega
          · omega
      · simp only [scan,allowed,Bool.not_eq_true']
        exact stopped _

theorem folded (valid : BinIndex.Valid p.ids p.active p.step) (amount : Nat) :
    loop p amount 64 (cursor p) (stop amount) = some (model p (keys p amount) amount) := by
  rw [iteration valid 64 p.limit (CodeBinAccumulator.initial p amount) (CodeBinCursor.start valid)
    (Nat.zero_add _) p.bounds.2,CodeBinCursor.candidates valid,CodeBinAccumulator.beginState]
  rfl

theorem closed (amount minimum : Nat) (full : Bool) (t : Trace) :
    close amount minimum full t = CodeBinReplay.accept amount minimum full t := by
  by_cases pos : 0 < amount - t.plan.remaining <;>
    by_cases all : amount - t.plan.remaining = amount <;>
      by_cases good : minimum ≤ t.plan.output <;> cases full <;>
        simp [close,CodeBinReplay.accept,guard,pos,all,good] <;> split <;> rfl

theorem executed (valid : BinIndex.Valid p.ids p.active p.step)
    (amount minimum : Nat) (full : Bool) :
    run p amount minimum full = SwapExecution.execute p amount minimum full := by
  change (simulate p amount).bind (close amount minimum full) = _
  by_cases out : 200000 < (BinCache.orient p.cfg.baseInput (cursor p)).natAbs
  · rw [(CodeBinCursor.outOfRange valid out).2.2.2]
    simp [simulate,outside,out]
  by_cases pos : 0 < amount
  · by_cases tick : Pricing.down amount 1 (inputTick p.cfg) = amount
    · have someTrace : simulate p amount = some (model p (keys p amount) amount) := by
        simp only [simulate,pos,tick,outside,out,decide_false,Bool.not_false,and_self,
          ite_true,folded valid]
      rw [someTrace,Option.bind_some,closed,SwapExecution.execute,SwapArithmetic.Projection.run]
      simp only [tick,true_and]
      rfl
    · simp [simulate,tick,SwapExecution.execute,SwapArithmetic.Projection.run]
  · simp only [simulate,pos,false_and,ite_false,Option.bind_none]
    cases result : SwapExecution.execute p amount minimum full with
    | none => rfl
    | some pair =>
      obtain ⟨g,v⟩ := pair
      obtain ⟨_,_,_,gt,le,_⟩ := SwapArithmetic.accepted result
      exact False.elim (pos (Nat.lt_of_lt_of_le gt le))

theorem agrees (image : CodeBinBundle.Checked f) (ok : CodeBinReplay.Matching e p step)
    (amount minimum : Nat) (full : Bool) :
    run p amount minimum full = CodeBinReplay.run f e p step amount minimum full := by
  rw [executed ok.links,CodeBinReplay.permitted image ok]

theorem paid (image : CodeBinBundle.Checked f) (ok : CodeBinReplay.Matching e p step)
    {minimum used output : Nat} {full : Bool}
    (result : run p amount minimum full = some (used,output)) :
    ∃ t, simulate p amount = some t ∧
      CodeBinReplay.Confirmed f e p step amount minimum used output full t := by
  change (simulate p amount).bind (close amount minimum full) = _ at result
  obtain ⟨t,trace,passed⟩ := Option.bind_eq_some_iff.mp result
  have same : CodeBinReplay.simulate f e p step amount = some t := by
    unfold simulate at trace
    split at trace
    · rename_i live
      rw [folded ok.links] at trace
      rw [CodeBinReplay.planned image ok live.1 ((RouteBinQuote.aligned _ _).mp live.2.1),trace]
    · contradiction
  rw [closed] at passed
  have matchResult : CodeBinReplay.run f e p step amount minimum full = some (used,output) := by
    rw [CodeBinReplay.run,same,Option.bind_some,passed]
  obtain ⟨u,approved⟩ := CodeBinReplay.confirmed image ok matchResult
  have eq := Option.some.inj (same.symm.trans approved.replayed)
  exact ⟨t,trace,eq.symm ▸ approved⟩

end SoraSwap.CodeBinForward
