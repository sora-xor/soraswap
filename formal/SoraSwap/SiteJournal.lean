/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SiteReplay
import SoraSwap.SourceProtection

/-!
Replay receives only the request order, the opening principal ledger and
the calculation context without a branch selector. Link the resulting
histories to the journal of an independently checked execution.
-/
namespace SoraSwap.SiteJournal
open SiteReplay (History Fits priced applyBatch histories recover Realizable)
open SiteCandidates (forget)
open SourceReplay (Rebuilt requests)
open SourceBatch (Inputs)
open SourceAudit (reconstruct)
open Ledger (State)
open RequestBook (Ticket)
open PostedHistory (Batch posted)
open MultiSigner (Step ledger invocations)
open SignerTimeline (Population)

variable {n : Nat} {p : Population} {env : Inputs n} {s : State n}
  {xs : List (Step p n)} {ks : List Ticket} {bs : List (Batch n)} {hs : History n}

def payments (s : State n) (xs : List (Step p n)) :=
  (posted s xs).map Batch.ops

theorem fits (ok : reconstruct env ks = some bs) (active : ∀ b ∈ bs, b.ops ≠ []) :
    Fits (priced env) ks (bs.map Batch.ops) := by
  unfold reconstruct at ok
  induction ks generalizing bs with
  | nil => cases ok; trivial
  | cons k ks ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨b,one,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rest,later,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨t,_,go⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨ops,found,done⟩ := Option.bind_eq_some_iff.mp go
    cases done
    exact ⟨active _ List.mem_cons_self,found,
      ih later (fun x h => active x (List.mem_cons_of_mem _ h))⟩

theorem journal (s : State n) (xs : List (Step p n)) :
    (payments s xs).flatten = (AssetHistory.journal s (invocations xs)).map Prod.snd := by
  rw [payments,← List.flatMap_def,SourceReplay.projection]

theorem member (ok : Rebuilt env s xs) :
    Realizable (forget env) s (requests s xs) (payments s xs) ∧
      applyBatch s (payments s xs).flatten = some (ledger s xs) := by
  have ran : applyBatch s (payments s xs).flatten = some (ledger s xs) := by
    rw [payments,← List.flatMap_def]
    have eq := ok.exactState
    rw [SourceReplay.replay,ok.exactBatches] at eq
    exact eq
  refine ⟨⟨ok.unique,⟨env,rfl,fits ok.exactBatches ?_⟩,_,ran⟩,ran⟩
  intro b mem
  obtain ⟨_,_,_,_,_,rfl,_,active⟩ := EdHistory.occurrence mem
  exact active

theorem recovered (ok : Rebuilt env s xs)
    (hit : recover (forget env) s (requests s xs) = some hs) :
    hs = payments s xs ∧
    hs.flatten = (AssetHistory.journal s (invocations xs)).map Prod.snd ∧
    applyBatch s hs.flatten = some (ledger s xs) := by
  obtain ⟨mem,run⟩ := member ok
  have eq := (SiteReplay.unique.mp hit).2 _ mem
  subst hs
  exact ⟨rfl,journal ..,run⟩

theorem conflict (ok : Rebuilt env s xs) :
    recover (forget env) s (requests s xs) = none ↔
      ∃ ys, Realizable (forget env) s (requests s xs) ys ∧ ys ≠ payments s xs := by
  constructor
  · intro missing
    apply Classical.byContradiction
    intro no
    have same : ∀ ys, Realizable (forget env) s (requests s xs) ys → ys = payments s xs := by
      intro ys yes
      exact Classical.byContradiction fun ne => no ⟨ys,yes,ne⟩
    have yes := SiteReplay.unique.mpr ⟨(member ok).1,same⟩
    rw [missing] at yes
    contradiction
  rintro ⟨ys,real,other⟩
  cases hit : recover (forget env) s (requests s xs) with
  | none => rfl
  | some h => exact False.elim (other (((SiteReplay.unique.mp hit).2 ys real).trans
      (recovered ok hit).1))

theorem prefixResult {d : PostedHistory.Policy n} {model : WriterAmounts.Model n}
    {ticks : AssetIntent.Ticket → Option (SourceBatch.Tick n)}
    (ok : SourceAudit.Reviewed d model ticks s xs)
    (l r : List (Step p n)) (split : xs = l ++ r) :
    let e := forget (SourceAudit.fromModel d model ticks)
    payments s l ∈ histories e s (requests s l) ∧
      ∀ h, recover e s (requests s l) = some h →
        h = payments s l ∧ applyBatch s h.flatten = some (ledger s l) := by
  have checked := SourceReplay.every ok split
  refine ⟨SiteReplay.exact.mpr (member checked).1,?_⟩
  intro h hit
  have found := recovered checked hit
  exact ⟨found.1,found.2.2⟩

end SoraSwap.SiteJournal
