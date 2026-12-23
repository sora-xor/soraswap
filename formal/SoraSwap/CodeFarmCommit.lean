/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmRuntime

/-! Refinement to the source-ordered program including the first failure
reason. No reachable-state premise is needed for this equality. -/
namespace SoraSwap.CodeFarmCommit
open CodeFarmRuntime
open CodeFarmClaim (Host Accurate)
open CodeFarmSelect (select)
open CodeFarmDecode (decoded expected)
open CodePolicy (Loaded)
open FarmCustody (Venue)
open FarmCalls (Request Site Snapshot find)
open FarmProgram (Outcome)
open Staking.Farm (Farm)

variable {n : Nat} {x : Loaded} {g : Host} {v : Venue n} {s : Snapshot n} {r : Request n}

theorem advanced (h : CodeFarmImage.Checked x) (a : Accurate g v)
    {k : Farm → Nat → Option (Outcome n)} {l : Farm → Nat → Outcome n}
    (same : ∀ f q, k f q = some (l f q)) :
    advance x.file g v s r k = some (FarmProgram.advance v s r l) := by
  rw [advance,a.emission,CodeFarmSlot.exactSlot h,FarmProgram.advance]
  cases FarmArithmetic.slot s.farm r.height v.rate s.totals.stake with
  | none => rfl
  | some pair =>
    obtain ⟨f,q⟩ := pair
    exact same f q

theorem owned (h : CodeFarmImage.Checked x) (key : String)
    {k : Site n → Option (Outcome n)} {l : Site n → Outcome n}
    (same : ∀ c, k c = some (l c)) :
    CodeFarmPayment.owner x.file s r key k = some (FarmProgram.owned s r key l) := by
  rw [CodeFarmPayment.owned h,FarmProgram.owned]
  cases find key s.positions with
  | none => rfl
  | some pair =>
    obtain ⟨actor,c⟩ := pair
    by_cases eq : actor = r.caller <;> simp [eq,same]

theorem stakeCall (h : CodeFarmImage.Checked x) (a : Accurate g v)
    (key : String) (q : Nat) (action : r.action = .stake key q) :
    stake x.file g v s r key q = some (FarmProgram.invoke v s r) := by
  rw [FarmProgram.invoke,action,stake,decoded h]
  by_cases zero : q = 0
  · simp [select,zero,expected]
  simp only [select,zero,ite_false,expected,Option.bind_eq_bind,Option.bind_some]
  apply advanced h a
  intro f _
  cases hit : find key s.positions with
  | none =>
    simp only [Option.map_none,Option.isNone_none,ite_true,a.credit]
    exact CodeFarmResize.deposited h false v s r f key q (create s f) zero
  | some pair =>
    obtain ⟨actor,c⟩ := pair
    simp only [Option.map_some,Option.isNone_some,Bool.false_eq_true,ite_false,
      CodeFarmPayment.owned h,hit,a.credit]
    by_cases eq : actor = r.caller
    · simp only [eq,ite_true]
      exact CodeFarmResize.deposited h _ _ _ _ _ _ _ _ zero
    simp [eq]

theorem unstakeCall (h : CodeFarmImage.Checked x) (a : Accurate g v)
    (key : String) (q : Nat) (action : r.action = .unstake key q) :
    unstake x.file g v s r key q = some (FarmProgram.invoke v s r) := by
  rw [FarmProgram.invoke,action,unstake]
  apply owned h
  intro c
  rw [decoded h]
  by_cases zero : q = 0
  · simp [select,zero,expected]
  simp only [select,zero,ite_false,expected,Option.bind_eq_bind,Option.bind_some]
  apply advanced h a
  intro f _
  by_cases enough : q ≤ c.position.stake
  · simp only [enough,decide_true,ite_true,a.credit]
    exact CodeFarmResize.withdrawn h _ _ _ _ _ _ _ _ zero enough
  simp [enough,FarmProgram.withdraw,Nat.lt_of_not_ge enough]

theorem exactCall (h : CodeFarmImage.Checked x) (a : Accurate g v)
    (s : Snapshot n) (r : Request n) :
    execute x.file g v s r = some (FarmProgram.invoke v s r) := by
  cases action : r.action with
  | syncSlot =>
    simp only [execute,action,sync,decoded h,select,expected,Option.bind_eq_bind,Option.bind_some,
      FarmProgram.invoke]
    exact advanced h a (fun _ _ => rfl)
  | fundRewards q =>
    simp only [execute,action,fund,decoded h,select,expected,Option.bind_eq_bind,Option.bind_some,
      FarmProgram.invoke]
    by_cases zero : q = 0
    · simp [zero]
    simp only [Nat.pos_of_ne_zero zero,decide_true,Bool.not_true,Bool.false_eq_true,zero,ite_false]
    exact advanced h a (fun f _ => CodeFarmResize.funded h v s r f q zero)
  | stake k q =>
    rw [execute,action]
    exact stakeCall h a k q action
  | unstake k q =>
    rw [execute,action]
    exact unstakeCall h a k q action
  | claim k =>
    simp only [execute,action,claim,FarmProgram.invoke]
    exact owned h k (fun c => advanced h a (fun f _ => CodeFarmClaim.harvested h a s r f k c))

end SoraSwap.CodeFarmCommit
