/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Fresh
import SoraSwap.SharedCheckExamples

/-!
Public batch fixtures for the account freshness check in isolation.
Profiles 0 and 1 name the same synthetic account. Profile 2 names
a different account. The two toy body encoders distinguish the request
and HTTP message comparisons without producing signatures. These
examples make no claim that a batch passed the other receipt checks.
-/
namespace SoraSwap.NativeC10FreshExample

open NativeC10Fresh (Accounts Hashes fresh request message join)
open SharedCheckExamples (post small changing lengthOnly)
open PermitFunding (payment)
open PostedHistory (Batch)

def who : Accounts := fun id => if id < 2 then ⟨0⟩ else ⟨1⟩
def twice : Batch 2 := {post 0 7 with ops := [payment,payment]}
def later : Batch 2 := {post 1 7 with tag := some (1,{(small 7).val with timestamp := 2})}

/-- Two equal payments in one batch consume one freshness entry. A
second batch under a different profile consumes a second entry. -/
theorem repeated :
    twice.ops = [payment,payment] ∧ fresh who lengthOnly [twice] = true ∧
    fresh who lengthOnly [twice,twice] = false ∧
    who 0 = who 1 ∧ request who twice ≠ request who later ∧
    message who lengthOnly twice ≠ message who lengthOnly later ∧
    fresh who lengthOnly [twice,later] = true := by
  decide +kernel

/-- Reject reuse of the request even if a profile supplies a different
message encoder and the second batch has fewer operations. -/
theorem requestReuse :
    request who twice = request who (post 1 7) ∧
    message who changing twice ≠ message who changing (post 1 7) ∧
    fresh who changing [twice] = true ∧ fresh who changing [post 1 7] = true ∧
    fresh who changing ([twice] ++ [post 1 7]) = false := by
  decide +kernel

/-- Different request bodies yield the same message under the fixture's
length-only encoder. Either request alone passes. -/
theorem messageReuse :
    request who twice ≠ request who (post 1 8) ∧
    message who lengthOnly twice = message who lengthOnly (post 1 8) ∧
    fresh who lengthOnly [twice] = true ∧ fresh who lengthOnly [post 1 8] = true ∧
    fresh who lengthOnly ([twice] ++ [post 1 8]) = false := by
  decide +kernel

/-- Equal request and message bytes at different accounts do not
conflict in this account-indexed check. -/
theorem separate :
    who 0 ≠ who 2 ∧
    (request who twice).map Prod.snd = (request who (post 2 7)).map Prod.snd ∧
    (message who lengthOnly twice).map Prod.snd =
      (message who lengthOnly (post 2 7)).map Prod.snd ∧
    fresh who lengthOnly [twice,post 2 7] = true := by
  decide +kernel

/-- A nonadjacent repeat crosses the join. This refusal holds for
every supplied body encoder. -/
theorem across (sha : Hashes) :
    fresh who sha ([twice,later] ++ [post 2 7,post 1 7]) = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  have cross := (join.mp pass).2.2
  exact (cross twice List.mem_cons_self (post 1 7) (List.mem_cons_of_mem _ List.mem_cons_self)).1 rfl

theorem combined :
    fresh who lengthOnly [twice,later] = true ∧
    fresh who lengthOnly [post 2 7,post 1 7] = true ∧
    fresh who lengthOnly ([twice,later] ++ [post 2 7,post 1 7]) = false := by
  exact ⟨by decide +kernel,by decide +kernel,across _⟩

end SoraSwap.NativeC10FreshExample
