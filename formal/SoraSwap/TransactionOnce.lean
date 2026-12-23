/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.WireList

/-! A payment receipt consumes the transaction signing message once
per verification key, across all accepted lists in a serial run. -/
namespace SoraSwap.TransactionOnce
open SigningFiles (Bytes)
open WireList (Capture)
open DetachedSigning.Projection (digest)

abbrev Stamp := String × Bytes
abbrev Book := List Stamp

def stamp (blake : Bytes → Bytes) (v : Capture) : Stamp :=
  (v.frame.headers.publicKey,digest blake v.frame.payload)

def reserve (blake : Bytes → Bytes) (used : Book) (vs : List Capture) : Option Book :=
  let next := used ++ vs.map (stamp blake)
  if next.Nodup then some next else none

variable {blake : Bytes → Bytes} {used next previous : Book} {vs us : List Capture}
  {v u : Capture} {i j : Nat}

theorem accepted : reserve blake used vs = some next ↔
    next = used ++ vs.map (stamp blake) ∧ next.Nodup := by
  unfold reserve
  simp only
  split <;> simp_all [eq_comm]

theorem empty (valid : used.Nodup) : reserve blake used [] = some used :=
  accepted.mpr ⟨by simp,valid⟩

theorem seen (pass : reserve blake used vs = some next) :
    used.Nodup ∧ (vs.map (stamp blake)).Nodup ∧ ∀ v ∈ vs, stamp blake v ∉ used := by
  obtain ⟨rfl,ok⟩ := accepted.mp pass
  rw [List.Nodup,List.pairwise_append] at ok
  exact ⟨ok.1,ok.2.1,fun v mem h => ok.2.2 _ h _ (List.mem_map.mpr ⟨_,mem,rfl⟩) rfl⟩

theorem retained (pass : reserve blake used vs = some next) :
    ∀ x, x ∈ next ↔ x ∈ used ∨ ∃ v ∈ vs, stamp blake v = x := by
  simp only [(accepted.mp pass).1,List.mem_append,List.mem_map,implies_true]

theorem spent (pass : reserve blake used vs = some next) (hit : v ∈ vs) :
    stamp blake v ∈ next :=
  (retained pass _).mpr (.inr ⟨v,hit,rfl⟩)

theorem stale (hit : v ∈ vs) (old : stamp blake v ∈ used) : reserve blake used vs = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  exact fun _ pass => (seen pass).2.2 v hit old

theorem unique (pass : reserve blake used vs = some next)
    (one : vs[i]? = some v) (two : vs[j]? = some u) (eq : stamp blake v = stamp blake u) :
    i = j := by
  have size := (List.getElem?_eq_some_iff.mp one).choose
  apply (List.Nodup.getElem?_inj (by simpa only [List.length_map] using size) (seen pass).2.1).mp
  simp only [List.getElem?_map,one,two,Option.map_some,eq]

theorem refused (one : vs[i]? = some v) (two : vs[j]? = some u) (diff : i ≠ j)
    (eq : stamp blake v = stamp blake u) : reserve blake used vs = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  exact fun _ pass => diff (unique pass one two eq)

theorem append (blake : Bytes → Bytes) (used : Book) (vs us : List Capture) :
    reserve blake used (vs ++ us) =
      (reserve blake used vs).bind (fun next => reserve blake next us) := by
  unfold reserve
  simp only [List.map_append,← List.append_assoc]
  by_cases h : (used ++ vs.map (stamp blake)).Nodup
  · simp [h]
  · have bad : ¬ ((used ++ vs.map (stamp blake)) ++ us.map (stamp blake)).Nodup :=
      fun h' => h ((List.sublist_append_left _ _).nodup h')
    rw [ite_eq_right bad,ite_eq_right h]
    rfl

theorem replay (first : reserve blake used vs = some previous)
    (one : v ∈ vs) (two : u ∈ us) (same : stamp blake v = stamp blake u) :
    reserve blake previous us = none :=
  stale two (same ▸ spent first one)

end SoraSwap.TransactionOnce
