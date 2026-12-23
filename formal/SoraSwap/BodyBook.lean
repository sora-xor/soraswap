/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.WriterBody

/-!
One book per observed history. Distinct credentials retain separate entries.
Browser retries of the same bytes under one key share a single allowance.
-/
namespace SoraSwap.BodyBook
open MultiSigner (Step Call)
open SignerTimeline (Population)
open Ledger (State)

variable {n : Nat} {p : Population} {xs front back : List (Step p n)} {x : Call n}

abbrev Body := Nat × CanonicalRequest.Bytes

def label (x : Call n) : Option Body := x.tag.map fun t => (t.1,t.2.val.body)

def browser : SignerTimeline.Event p → Option Body
  | .send k (.browser delivery) => some (k,delivery.sent.req.body)
  | _ => none

def unique {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | b :: bs => if b ∈ bs then unique bs else b :: unique bs

def book (xs : List (Step p n)) := unique ((MultiSigner.events xs).filterMap browser)

theorem membership {α : Type} [DecidableEq α] (b : α) (bs : List α) : b ∈ unique bs ↔ b ∈ bs := by
  induction bs with
  | nil => simp [unique]
  | cons x xs ih =>
    rw [unique]
    split
    · rename_i mem
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun h => h.elim (fun eq => eq.symm ▸ mem) id⟩
    simp [ih]

theorem once {α : Type} [DecidableEq α] (bs : List α) : (unique bs).Nodup := by
  induction bs with
  | nil => simp [unique]
  | cons x xs ih =>
    rw [unique]
    split
    · exact ih
    exact List.nodup_cons.mpr ⟨fun mem => by have := (membership _ _).mp mem; contradiction,ih⟩

theorem distinct (xs : List (Step p n)) : (book xs).Nodup := by
  exact once _

def paid (s : State n) (x : Call n) := Ledger.commit x.inv.auth s x.inv.ops

theorem bounded {α : Type} (cs ls : List α) (price : α → Nat)
    (once : cs.Nodup) (seen : ∀ b ∈ cs, b ∈ ls) :
    (cs.map price).sum ≤ (ls.map price).sum := by
  induction cs generalizing ls with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨missing,valid⟩ := List.nodup_cons.mp once
    obtain ⟨l,r,rfl⟩ := List.append_of_mem (seen b List.mem_cons_self)
    have less := ih (l ++ r) valid (by
      intro x mem
      have found := seen x (List.mem_cons_of_mem b mem)
      simp only [List.mem_append,List.mem_cons] at found ⊢
      rcases found with left | rfl | right
      · exact .inl left
      · contradiction
      exact .inr right)
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at less ⊢
    omega

theorem duplicate (cs : List Body) (twice : ¬cs.Nodup) :
    ∃ l b m r, cs = l ++ b :: m ++ b :: r := by
  induction cs with
  | nil => simp at twice
  | cons b bs ih =>
    by_cases seen : b ∈ bs
    · obtain ⟨m,r,rfl⟩ := List.append_of_mem seen
      exact ⟨[],b,m,r,rfl⟩
    obtain ⟨l,c,m,r,eq⟩ := ih fun no => twice (List.nodup_cons.mpr ⟨seen,no⟩)
    exact ⟨b :: l,c,m,r,by rw [eq]; rfl⟩

theorem earlier {key : Nat} {req : CanonicalRequest.Accepted}
    {users : MultiSigner.Directory} {i : WriterBody.Input}
    (split : xs = front ++ .invoke x :: back)
    (sent : WriterBody.Released users front key req i) :
    (key,req.val.body) ∈ book xs := by
  obtain ⟨delivery,sig,mem,same,_⟩ := sent
  unfold book
  rw [membership,List.mem_filterMap]
  refine ⟨.send key (.browser delivery),?_,?_⟩
  · simp [split,MultiSigner.events] at mem ⊢
    exact .inl mem
  simp [browser,same]

end SoraSwap.BodyBook
