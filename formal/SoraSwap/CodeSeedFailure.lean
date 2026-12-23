/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSeedRuntime

/-! Separate preflight refusal from a late pool failure. A failed
parent frame may contain two calls to move_seed followed by a nested
call. Neither the prefix nor the proposed transfers commit on abort. -/
namespace SoraSwap.CodeSeedFailure
open CodePolicy (Loaded)
open CodeSeedRules (seedInput check reply)
open CodeSeedMachine (Result)
open CodeSeedGuards (inspect)
open CodeSeedDecode (effects)
open CodeSeedRuntime (prepare atomic)
open SeedPosted (Manager State)

def failed (code : Nat) : Result := ⟨.aborted 2 code,[]⟩

def late : Result := ⟨.aborted 2 9,
  [.call 639 .move [.field 11,.field 10,.field 6,.baseQty],
   .call 666 .move [.field 11,.field 10,.field 8,.quoteQty],
   .nested 685 (.field 4) (.lit 27) [.baseQty,.quoteQty] 112]⟩

def refusal (n : CodeSeedMachine.Seed) : Option Result :=
  match n with
  | .paused => some (failed 5)
  | .authority => some (failed 7)
  | .base | .quote => some (failed 8)
  | .shares => some late
  | .valid => none

theorem projected (p : CodeSeedMachine.Seed) (r : Result) (eq : refusal p = some r) :
    effects (CodeSeedSpec.spec (.seed p)) = r := by
  cases p <;> cases eq <;> rfl

variable {n : Nat} {x : Loaded} (h : CodeSeedImage.Checked x)
  {c : Manager n} {s : State n} {sender : Fin n} {u w minted : Nat} {r : Result}

include h

theorem rejected
    (deny : refusal (check c.paused c.allowedFactory sender u w minted) = some r)
    (s : State n) (height : Nat) :
    (inspect x.file (seedInput c.paused c.allowedFactory sender u w minted)).map effects = some r ∧
    prepare x.file c s sender height u w minted = none := by
  refine ⟨by rw [reply h,Option.map_some,projected _ _ deny],?_⟩
  simp only [prepare,CodeSeedRules.recognized h]
  split
  · rename_i ok
    obtain ⟨off,same,a,b,d⟩ := ok
    simp [check,off,same,Nat.ne_of_gt a,Nat.ne_of_gt b,Nat.ne_of_gt d,refusal] at deny
  · rfl

theorem zero (active : c.paused = false) (a : 0 < u) (b : 0 < w)
    (s : State n) (height : Nat) (tentative : Ledger.State n) :
    (inspect x.file (seedInput c.paused c.allowedFactory c.allowedFactory u w 0)).map effects =
      some late ∧
    atomic s ((prepare x.file c s c.allowedFactory height u w 0).map fun o => (o,tentative)) =
      (s.ledger,s.totals,s.slot,none) := by
  have deny : refusal (check c.paused c.allowedFactory c.allowedFactory u w 0) = some late := by
    simp [check,active,Nat.ne_of_gt a,Nat.ne_of_gt b,refusal]
  obtain ⟨ok,fail⟩ := rejected h deny s height
  exact ⟨ok,by rw [fail]; rfl⟩

end SoraSwap.CodeSeedFailure
