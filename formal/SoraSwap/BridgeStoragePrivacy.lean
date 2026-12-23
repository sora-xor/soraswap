/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeStorageAudit

/-! The private storage review cannot distinguish two authenticated
databases agreeing on the selected paths. The commitments, witnesses
and all other values may differ. No equality of public hashes is claimed. -/
namespace SoraSwap.BridgeStoragePrivacy
open StateRoot (Bytes)
open StatePoint (Store Proof read commitment)
open StateJournal (opening verified)
open BridgeStorageReads (paths)
open BridgeStorageTerms (scope)
open BridgeStorageAudit (review)
open CodeC10GuestCalls (Invocation)

structure Certified (keys : List Bytes) (db : Store) (ps : List Proof) : Prop where
  trust : CodeC10Cells.Trust db ps
  shape : ps.map Proof.path = keys
  checked : verified (commitment db) ps = true

def Agree (keys : List Bytes) (a b : Store) :=
  ∀ k ∈ keys, read a k = read b k

variable {keys : List Bytes} {a b : Store} {ps qs : List Proof}

theorem projection (ok : Certified keys a ps) (k : Bytes) :
    opening ps k = if k ∈ keys then some (read a k) else none := by
  have ext := StateJournal.opened ok.trust.fits ok.checked ok.trust.safe
  have domain : (opening ps k).isSome = true ↔ k ∈ keys := by
    rw [← ok.shape]
    simp only [opening,Option.isSome_map,List.find?_isSome,decide_eq_true_eq,List.mem_map]
  split
  · rename_i mem
    have existsValue := domain.mpr mem
    cases seen : opening ps k with
    | none => simp [seen] at existsValue
    | some raw => exact congrArg some (ext k raw seen).symm
  · rename_i absent
    cases seen : opening ps k with
    | none => rfl
    | some raw => exact False.elim (absent (domain.mp (by rw [seen]; rfl)))

theorem restricted (left : Certified keys a ps) (right : Certified keys b qs) :
    opening ps = opening qs ↔ Agree keys a b := by
  constructor
  · intro eq k mem
    have same := congrFun eq k
    rw [projection left,projection right,ite_eq_left mem,ite_eq_left mem] at same
    exact Option.some.inj same
  · intro same
    funext k
    rw [projection left,projection right]
    split
    · exact congrArg some (same k (by assumption))
    · rfl

variable {n : Nat} {c : StateCell.Codec} {m : BridgePosted.Manager n}
  {p : BridgeRetirement.Permit n} {coin : String} {j : Invocation}

theorem privateReview (r : AssetInstruction.Resolution n) (locked : Nat)
    (left : Certified (paths (scope c m p coin)) a ps)
    (right : Certified (paths (scope c m p coin)) b qs)
    (same : Agree (paths (scope c m p coin)) a b) :
    review c m r p coin locked (commitment a) ps j =
    review c m r p coin locked (commitment b) qs j := by
  have eq := (restricted left right).mpr same
  simp only [review,BridgeStorageReads.check,left.shape,right.shape,left.checked,right.checked,eq]

/-- Allow both stale private memory and unrelated database cells to vary.
The selected audit outcome includes rejection as well as any patch. -/
theorem independent {f mem} (r : AssetInstruction.Resolution n) (locked : Nat)
    (left : Certified (paths (scope c m p coin)) a ps)
    (right : Certified (paths (scope c m p coin)) b qs)
    (same : Agree (paths (scope c m p coin)) a b)
    (start : CodeC10Guest.setup j.ctx j.root j.regs = some f)
    (change : CodeC10GuestPrivacy.Fresh f j.mem mem) :
    review c m r p coin locked (commitment a) ps j =
    review c m r p coin locked (commitment b) qs {j with mem := mem} :=
  (privateReview r locked left right same).trans (BridgeStorageAudit.hidden start change)

end SoraSwap.BridgeStoragePrivacy
