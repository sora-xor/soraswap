/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QuotedSize
import SoraSwap.CallBinding
import SoraSwap.ArgumentSize

/-! Space needed by the canonical JSON argument object. This counts
quoted UTF-8 keys and values, colons, commas and both braces. -/
namespace SoraSwap.ObjectSize

open QuotedSize (width append cons)
open PayloadMetadata (quoted)
open AssetPayload (Fields item object encode)
open AssetSignatures (all)
open ArgumentObject (bytes ordered)

def Fits (x : String × String) :=
  (quoted x.1).length ≤ 27 ∧ (quoted x.2).length ≤ 512

theorem live : ∀ s ∈ all, s.keys.length ≤ 13 ∧ ∀ k ∈ s.keys, (quoted k).length ≤ 27 := by
  have h : all.all (fun s => decide (s.keys.length ≤ 13) &&
      s.keys.all (fun k => decide ((quoted k).length ≤ 27))) = true := by decide +kernel
  simpa only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] using h

theorem pair {x : String × String} (ok : Fits x) : width (item x) ≤ 540 := by
  rw [item,append,cons,show (':' : Char).utf8Size = 1 from rfl]
  change (quoted x.1).length + (1 + (quoted x.2).length) ≤ 540
  unfold Fits at ok
  omega

theorem joined (xs : Fields) (ok : ∀ x ∈ xs, Fits x) :
    width ([','].intercalate (xs.map item)) ≤ 541 * xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have head := pair (ok _ List.mem_cons_self)
    have tail := ih (fun y h => ok y (List.mem_cons_of_mem x h))
    cases xs with
    | nil =>
      rw [List.map_cons,List.map_nil,List.intercalate_singleton]
      exact Nat.le_trans head (by simp)
    | cons y ys =>
      rw [List.map_cons,List.map_cons,List.intercalate_cons_cons,append,append,
        show width [','] = 1 from rfl,List.length_cons]
      rw [List.map_cons] at tail
      omega

theorem total (xs : Fields) (ok : ∀ x ∈ xs, Fits x) :
    (bytes xs).length ≤ 541 * xs.length + 2 := by
  have perm := ArgumentObject.ordered_perm xs
  have inside := joined (ordered xs) fun x h => ok x (perm.mem_iff.mp h)
  rw [perm.length_eq] at inside
  unfold bytes ArgumentObject.render encode
  split
  · change 0 ≤ _
    exact Nat.zero_le _
  · change width ('{' :: object (ordered xs)) ≤ _
    rw [cons,object,append,show ('{' : Char).utf8Size = 1 from rfl,show width ['}'] = 1 from rfl]
    omega

theorem ticket {entries network users t vs} (abi : AssetABI.Complete entries all)
    (valid : AssetIntent.Valid network users all t)
    (read : AssetValues.decode t.args t.signature.params = some vs)
    (values : ∀ x ∈ vs, (quoted x.2.text).length ≤ 512) :
    (bytes t.args).length ≤ 7035 := by
  obtain ⟨arity,keys⟩ := live _ valid.declared
  have shape := (valid.payload abi).2.1
  have count := shape.length_eq
  rw [List.length_map] at count
  refine Nat.le_trans (total _ ?_) (by omega)
  intro x mem
  obtain ⟨v,found,same⟩ := (AssetValues.complete abi valid read).2.2.2 x mem
  have size := values (x.1,v) found
  dsimp only at size
  rw [same] at size
  exact ⟨keys x.1 (shape.mem_iff.mp (List.mem_map.mpr ⟨x,mem,rfl⟩)),
    size⟩

theorem admitted {entries network users t vs} {chain : UInt16}
    (abi : AssetABI.Complete entries all) (valid : AssetIntent.Valid network users all t)
    (typed : AssetValues.decode (ArgumentOperands.canonical t) t.signature.params = some vs) :
    ∀ p, MixedRows.Allowed p chain vs → (bytes t.args).length ≤ 7035 := by
  rw [ArgumentOperands.typed abi valid] at typed
  intro p allowed
  apply ticket abi valid typed
  intro x mem
  exact ArgumentSize.bound ((AssetValues.decoded typed).2 x mem).2 (allowed x mem)

end SoraSwap.ObjectSize
