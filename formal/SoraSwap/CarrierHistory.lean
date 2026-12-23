/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CarrierIndex

namespace SoraSwap.CarrierHistory
open SigningFiles (Bytes)
open CarrierIndex (State Sound publish)

def append (s : State) : List (List Bytes) → Option State
  | [] => some s
  | ids :: blocks => (publish s s.tip ids).bind (fun next => append next blocks)

variable {s t u : State} {blocks more : List (List Bytes)} {key : Bytes}
  {parent h : Nat} {ids : List Bytes}

theorem joined : append s (blocks ++ more) = some u ↔
    ∃ mid, append s blocks = some mid ∧ append mid more = some u := by
  induction blocks generalizing s with
  | nil => simp [append]
  | cons ids rest ih =>
    simp only [List.cons_append,append,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨mid,ok,tail⟩
      obtain ⟨next,one,two⟩ := ih.mp tail
      exact ⟨next,⟨mid,ok,one⟩,two⟩
    · rintro ⟨next,⟨mid,ok,one⟩,two⟩
      exact ⟨mid,ok,ih.mpr ⟨next,one,two⟩⟩

theorem depth (ok : append s blocks = some t) :
    t.tip = s.tip + blocks.length := by
  induction blocks generalizing s with
  | nil => cases ok; rfl
  | cons ids rest ih =>
    obtain ⟨next,one,two⟩ := Option.bind_eq_some_iff.mp ok
    rw [ih two,(CarrierIndex.progress one).2.1,List.length_cons]
    omega

theorem unchanged (ok : append s blocks = some t) (same : s.tip = t.tip) : s = t := by
  have eq := depth ok
  have nil := List.eq_nil_of_length_eq_zero (show blocks.length = 0 by omega)
  subst blocks
  exact Option.some.inj ok

theorem retained (sound : Sound s) (ok : append s blocks = some t) :
    Sound t ∧ ∀ k i, s.lookup k = some i → t.lookup k = some i := by
  induction blocks generalizing s with
  | nil => cases ok; exact ⟨sound,fun _ _ h => h⟩
  | cons ids rest ih =>
    obtain ⟨next,one,two⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨safe,keep⟩ := ih (CarrierIndex.preserved sound one) two
    exact ⟨safe,fun k i hit => keep k i (CarrierIndex.stable sound one hit)⟩

theorem atHeight (sound : Sound s) (ok : append s (blocks ++ ids :: more) = some t)
    (hit : key ∈ ids) : t.lookup key = some (s.tip + blocks.length + 1) := by
  obtain ⟨mid,one,tail⟩ := joined.mp ok
  obtain ⟨next,two,rest⟩ := Option.bind_eq_some_iff.mp tail
  apply (retained (CarrierIndex.preserved (retained sound one).1 two) rest).2
  rw [CarrierIndex.recorded two,ite_eq_left hit,(CarrierIndex.progress two).2.1,depth one]

theorem unique (sound : Sound s) (ok : append s blocks = some t) :
    blocks.flatten.Nodup ∧ ∀ k ∈ blocks.flatten, s.lookup k = none := by
  induction blocks generalizing s with
  | nil => simp
  | cons ids rest ih =>
    obtain ⟨next,one,two⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨distinct,new⟩ := ih (CarrierIndex.preserved sound one) two
    obtain ⟨_,prior,noDup,_⟩ := (CarrierIndex.fresh sound).mp one
    have disjoint : ∀ k ∈ ids, k ∉ rest.flatten := by
      intro k here later
      have eq := new k later
      rw [CarrierIndex.recorded one,ite_eq_left here] at eq
      contradiction
    rw [List.flatten_cons,List.nodup_append]
    refine ⟨⟨noDup,distinct,fun k x l y eq => disjoint k x (eq.symm ▸ y)⟩,?_⟩
    intro k member
    rcases List.mem_append.mp member with hit|hit
    · exact prior k hit
    · have eq := new k hit
      rwa [CarrierIndex.recorded one,ite_eq_right (fun h => disjoint k h hit)] at eq

theorem refused (sound : Sound s) (ok : append s blocks = some t)
    (entry : s.lookup key = some h) (hit : key ∈ ids) : publish t parent ids = none := by
  obtain ⟨safe,keep⟩ := retained sound ok
  have seen := keep key h entry
  exact CarrierIndex.refuse seen (safe key h seen).2 hit

end SoraSwap.CarrierHistory
