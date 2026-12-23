/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.LifeInventory

/-! Keys are compact encodings of UUIDv4 identifiers. A bare incarnation
carries a 32-byte marked hash. Reject the zero-payload sentinel, even
when the marker bit is present. -/
namespace SoraSwap.LifeCodec
open StateRoot (Bytes)
open QuantityLifecycle (aid definition)
open KeyedImage (Extract)
open LifeInventory (paired)

def uuid (raw : Bytes) :=
  let id := aid raw
  decide (definition id = raw ∧ (id.getD 6 0 >>> 4) = 4 ∧ (id.getD 8 0 &&& 192) = 128)

def valid (hash : Bytes) :=
  decide (hash.length = 32 ∧ (hash.getD 31 0 &&& 1) = 1 ∧ hash ≠ List.replicate 31 0 ++ [1])

def token (raw : Bytes) := decide (raw = 32 :: raw.tail) && valid raw.tail

def endpoint (defs tokens : Extract) :=
  paired defs tokens && tokens.cells.all (fun pair => uuid pair.1 && token pair.2)

variable {k v : Bytes} {defs tokens : Extract}

theorem identifier (ok : uuid k = true) :
    (aid k).length = 16 ∧ definition (aid k) = k ∧
    (aid k |>.getD 6 0) >>> 4 = 4 ∧ ((aid k).getD 8 0 &&& 192) = 128 := by
  exact ⟨by simp [aid], of_decide_eq_true ok⟩

theorem exact : token v = true ↔
    ∃ hash : Bytes, v = 32 :: hash ∧ hash.length = 32 ∧
      (hash.getD 31 0 &&& 1) = 1 ∧ hash ≠ List.replicate 31 0 ++ [1] := by
  constructor
  · intro ok
    exact ⟨v.tail,of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1,
      of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2⟩
  · rintro ⟨hash,rfl,good⟩
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,decide_eq_true good⟩

theorem wellFormed (ok : endpoint defs tokens = true) (seen : tokens.image k = some v) :
    uuid k = true ∧ token v = true := by
  simp only [endpoint,Bool.and_eq_true,List.all_eq_true] at ok
  exact ok.2 (k,v) (KeyedImage.found seen)

theorem linked (ok : endpoint defs tokens = true) (k : Bytes) :
    (∃ row, defs.image k = some row) ↔
      ∃ tok, tokens.image k = some tok ∧ uuid k = true ∧ token tok = true := by
  rw [LifeInventory.correspondence (Bool.and_eq_true_iff.mp ok).1]
  exact ⟨fun ⟨tok,h⟩ => ⟨tok,h,wellFormed ok h⟩,fun ⟨tok,h,_⟩ => ⟨tok,h⟩⟩

end SoraSwap.LifeCodec
