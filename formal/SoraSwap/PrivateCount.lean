/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrivateReplay

/-!
Every committed nonempty invocation consumes a distinct earlier browser
send position. Count occurrences in the observed prefix, including sends
with equal contents. A batch may contain several ledger operations.
-/
namespace SoraSwap.PrivateCount

open Ledger (State)
open MultiSigner (Step events ledger)
open PostedHistory (posted batch)
open PrivateReplay (FromRead)
open SharedSeries (Protected ledger_append)
open SignerTimeline (Population Event)

variable {p : Population} {n : Nat} {s : State n}
  {steps earlier later left segment : List (Step p n)}

def browser : Event p → Bool
  | .send _ (.browser _) => true
  | _ => false

theorem single (s : State n) (step : Step p n) :
    posted s [step] = [] ∨
      ∃ x t, step = .invoke x ∧ Ledger.run x.inv.auth s x.inv.ops = some t ∧
        x.inv.ops ≠ [] ∧ posted s [step] = [batch x] := by
  cases step with
  | observe e =>
    left
    cases e with
    | send _ msg => cases msg <;> rfl
    | _ => rfl
  | invoke x =>
    cases ran : Ledger.run x.inv.auth s x.inv.ops with
    | none =>
      left
      simp [posted,SignerAudit.inputs,SignerAudit.projectStep,EffectAudit.batches,ran]
    | some t =>
      by_cases active : x.inv.ops ≠ []
      · refine .inr ⟨x,t,rfl,ran,active,?_⟩
        simp [posted,SignerAudit.inputs,SignerAudit.projectStep,EffectAudit.batches,ran,active]
      · left
        simp [posted,SignerAudit.inputs,SignerAudit.projectStep,EffectAudit.batches,ran,active]

/-- Assign one distinct send index to each posting in the segment.
    The send may belong to an earlier interval. -/
private theorem assign (safe : Protected s steps) (split : steps = left ++ segment ++ later) :
    ∃ used : List Nat, used.Nodup ∧ used.length = (posted (ledger s left) segment).length ∧
      ∀ i ∈ used, i < (events (left ++ segment)).length ∧
        ∃ c, left.length ≤ c ∧ FromRead s steps c i := by
  induction segment generalizing left with
  | nil => exact ⟨[],by simp,rfl,by simp⟩
  | cons step rest ih =>
    obtain ⟨used,distinct,size,origins⟩ := ih (left := left ++ [step])
      (by simpa [List.append_assoc] using split)
    simp only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] at origins
    have smaller : ∀ i ∈ used, i < (events (left ++ step :: rest)).length ∧
        ∃ c, left.length ≤ c ∧ FromRead s steps c i := by
      intro i hit
      obtain ⟨lt,c,bound,read⟩ := origins i hit
      exact ⟨lt,c,Nat.le_of_succ_le bound,read⟩
    have count : (posted (ledger s left) (step :: rest)).length =
        (posted (ledger s left) [step]).length + used.length := by
      rw [size,ledger_append]
      simpa using congrArg List.length (PostedHistory.append (ledger s left) [step] rest)
    rcases single (ledger s left) step with empty | ⟨x,t,rfl,ran,active,one⟩
    · exact ⟨used,distinct,by simp [count,empty],smaller⟩
    have loc : steps = left ++ .invoke x :: (rest ++ later) := by
      simpa [List.append_assoc] using split
    obtain ⟨i,lt,read⟩ := PrivateReplay.earlier safe loc ran active
    have fresh : i ∉ used := by
      intro hit
      obtain ⟨_,c,bound,other⟩ := origins i hit
      exact (Nat.ne_of_lt bound) (PrivateReplay.unique safe read other)
    refine ⟨i :: used,List.nodup_cons.mpr ⟨fresh,distinct⟩,by simp [count,one,Nat.add_comm],?_⟩
    intro j hit
    rcases List.mem_cons.mp hit with rfl | hit
    · refine ⟨?_,left.length,Nat.le_refl _,read⟩
      rw [show events (left ++ .invoke x :: rest) = events left ++ events rest by simp [events],
        List.length_append]
      omega
    · exact smaller _ hit

theorem prefix_bound (safe : Protected s steps) (split : steps = earlier ++ later) :
    (posted s earlier).length ≤ ((events earlier).filter browser).length := by
  obtain ⟨used,distinct,size,origins⟩ := assign (left := []) (segment := earlier)
    (later := later) safe split
  let es := events earlier
  let slots := es.zipIdx.filter (browser ∘ Prod.fst)
  have subset : used ⊆ slots.map Prod.snd := by
    intro i hit
    obtain ⟨lt,_,_,read⟩ := origins _ hit
    change i < es.length at lt
    obtain ⟨_,_,_,_,_,_,j,d,_,_,_,_,_,_,atSend⟩ := read
    have whole : events steps = es ++ events later := by rw [split]; simp [es,events]
    rw [whole,List.getElem?_append_left lt] at atSend
    exact List.mem_map.mpr ⟨(.send j (.browser d),i),
      List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr atSend,rfl⟩,rfl⟩
  have bound := distinct.length_le_of_subset subset
  have eq := congrArg (List.filter browser) (List.zipIdx_map_fst 0 es)
  rw [List.filter_map] at eq
  change slots.map Prod.fst = es.filter browser at eq
  rw [size,List.length_map] at bound
  change (posted s earlier).length ≤ (es.filter browser).length
  rw [← eq,List.length_map]
  exact bound

theorem bound (safe : Protected s steps) :
    (posted s steps).length ≤ ((events steps).filter browser).length := by
  exact prefix_bound (later := []) safe (List.append_nil _).symm

end SoraSwap.PrivateCount
