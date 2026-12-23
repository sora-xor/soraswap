/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SourceAudit

/-!
Rebuild the principal ledger from the ordered committed request identifiers
and signed bytes. The grant check belongs to the original execution. Offline
replay checks the policy and funding rules and grants no new authority.
-/
namespace SoraSwap.SourceReplay
open MultiSigner (Step ledger invocations journal)
open PostedHistory (Policy Batch posted batch)
open SourceBatch (Inputs Tick)
open SourceAudit (Reviewed keys reconstruct fromModel)
open Ledger (State)
open SignerTimeline (Population)
open WriterAmounts (Model)
open RequestBook (Ticket)

variable {n : Nat} {p q : Population} {s : State n} {xs l r : List (Step p n)}
  {ys : List (Step q n)} {d : Policy n} {m : Model n} {ticks : AssetIntent.Ticket → Option (Tick n)}
  {env : Inputs n}

def requests (s : State n) (xs : List (Step p n)) := keys (posted s xs)

def replay (env : Inputs n) (s : State n) (ks : List Ticket) : Option (State n) := do
  let bs ← reconstruct env ks
  Ledger.run (fun _ _ => true) s (bs.flatMap Batch.ops)

theorem projection (s : State n) (xs : List (Step p n)) :
    (posted s xs).flatMap Batch.ops =
      (AssetHistory.journal s (invocations xs)).map Prod.snd := by
  rw [← MultiSigner.forget,WriterReceipt.flatten]
  simp [posted,List.flatMap_map,List.map_flatMap,Function.comp_def,batch,MultiSigner.Row.drop]

structure Rebuilt (env : Inputs n) (s : State n) (xs : List (Step p n)) : Prop where
  exactBatches : reconstruct env (requests s xs) = some (posted s xs)
  exactState : replay env s (requests s xs) = some (ledger s xs)
  independent : EffectAudit.accept env.users s xs (SourceBatch.predict env) = true
  unique : (requests s xs).Nodup
  seen : requests s xs ⊆ RequestBook.book xs

theorem verified (ok : Reviewed d m ticks s xs) : Rebuilt (fromModel d m ticks) s xs := by
  have exactBatches := SourceAudit.ordered (bs := posted s xs) (fun _ => SourceAudit.occurrence ok)
  have accepted := SourceAudit.rechecked ok
  have observed := PostedBook.observed accepted (fun _ => true)
  have keep (bs : List (Batch n)) : bs.filter (fun _ => true) = bs := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [ih]
  simp only [PostedBook.used,keep] at observed
  refine ⟨exactBatches,?_,accepted,observed.1,observed.2⟩
  simp only [replay,requests,exactBatches,Option.bind_eq_bind,Option.bind_some,projection]
  exact AssetReplay.reconstruct s (invocations xs)

theorem same (first : Rebuilt env s xs) (second : Rebuilt env s ys)
    (sameKeys : requests s xs = requests s ys) :
    posted s xs = posted s ys ∧ ledger s xs = ledger s ys := by
  apply And.intro <;> apply Option.some.inj
  · rw [← first.exactBatches,← second.exactBatches,sameKeys]
  rw [← first.exactState,← second.exactState,sameKeys]

theorem every (ok : Reviewed d m ticks s xs) (split : xs = l ++ r) :
    Rebuilt (fromModel d m ticks) s l :=
  verified (ok.before split)

end SoraSwap.SourceReplay
