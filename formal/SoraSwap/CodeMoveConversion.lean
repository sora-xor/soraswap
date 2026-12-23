/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMoveScale
import SoraSwap.NumericFrame

/-!
QUANTITY_FROM_INT constructs a decimal with scale zero and rejects
negative mantissas. The guard in perps calls it only for a positive
integer. Include the exact authenticated input and output envelopes
under the numeric codec, conditional on ordinary host service success.
-/
namespace SoraSwap.CodeMoveConversion
open CodeMoveSpec
open NumericScalar (Scalar Valid value)
open NumericFrame (parse envelope)
open AssetNumber (Fits)
open NoritoChecksum (Bytes)
open CodePolicy (Loaded)

set_option exponentiation.threshold 512

def integer (z : Int) : Scalar := ⟨.integer,z,0⟩

def quantity (z : Int) : Scalar := ⟨.quantity,z,0⟩

def convert (z : Int) :=
  if 0 ≤ z then AssetNumber.quantity z.toNat.repr else none

def typed (h : Host) := {h with convert := convert}

def unpack (raw : Bytes) : Option Int := do
  let x ← parse raw
  guard (x.kind = .integer)
  return x.m

def output (raw : Bytes) : Option Bytes := do
  let z ← unpack raw
  guard (0 ≤ z)
  return envelope (quantity z)

variable {z : Int} {raw : Bytes} {n : Nat} {c : Call n} {files : List Loaded}

theorem exact : convert z =
    if Fits z ∧ 0 ≤ z then some (z.toNat * 10^28) else none := by
  rw [convert,AssetNumber.quantity_repr]
  unfold Fits
  repeat' first | rfl | split | omega

theorem sound (h : Host) : (typed h).Sound := by
  intro m q pos ok
  change convert m = some q at ok
  rw [exact] at ok
  split at ok
  · exact (Option.some.inj ok).symm
  · contradiction

theorem input : unpack raw = some z ↔ Fits z ∧ raw = envelope (integer z) := by
  constructor
  · intro ok
    simp only [unpack,Option.bind_eq_bind,Option.bind_eq_some_iff,guard,Option.pure_def] at ok
    obtain ⟨⟨k,m,d⟩,read,_,good,eq⟩ := ok
    obtain ⟨valid,rfl⟩ := NumericFrame.exact.mp read
    simp at good eq
    subst k z
    have scale := valid.2.2.1 rfl
    change d = 0 at scale
    subst d
    exact ⟨valid.1,rfl⟩
  · rintro ⟨fits,rfl⟩
    have valid : Valid (integer z) := by
      refine ⟨fits,by simp [integer],fun _ => rfl,by simp [integer],?_⟩
      change (AssetNumber.integer z.repr).map _ = _
      rw [AssetNumber.integer_repr,ite_eq_left fits]
      rfl
    rw [unpack,NumericFrame.exact.mpr ⟨valid,rfl⟩]
    rfl

theorem emitted (fits : Fits z) (pos : 0 ≤ z) :
    parse (envelope (quantity z)) = some (quantity z) ∧
    value (quantity z) = .quantity (z.toNat * 10^28) := by
  obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le pos
  have val : value (quantity (m : Int)) = .quantity (m * 10^28) := by
    change AssetValues.Value.quantity ((m : Int) * 10^28).toNat = _
    rfl
  refine ⟨NumericFrame.exact.mpr ⟨⟨fits,by simp [quantity],by simp [quantity],fun _ => pos,?_⟩,rfl⟩,val⟩
  rw [val]
  have dot : '.' ∉ m.repr.toList := by
    rw [Nat.toList_repr]
    intro hit
    have digit := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hit
    contradiction
  have whole : AssetNumber.parts m.repr = some ((m : Int),0) := by
    rw [AssetNumber.parts,List.splitOn_eq_singleton dot]
    change (AssetNumber.signed (m : Int).repr.toList).map _ = _
    rw [AssetNumber.signed_repr]
    rfl
  change (AssetNumber.parts (AssetNumber.magnitude (m * 10^28))).map _ = _
  simp [AssetNumber.magnitude,Nat.mul_div_cancel _ (by decide : 0 < 10^28),whole,quantity]

theorem result (read : unpack raw = some z) (pos : 0 < z) :
    output raw = some (envelope (quantity z)) ∧
    parse (envelope (quantity z)) = some (quantity z) ∧
    value (quantity z) = .quantity (z.toNat * 10^28) :=
  ⟨by simp [output,read,guard,Int.le_of_lt pos],emitted (input.mp read).1 (Int.le_of_lt pos)⟩

theorem payment (ok : CodeMoveImage.Bundle files) (kind : c.kind = .perps)
    (arg : unpack raw = some c.whole) (h : Host) :
    CodeMoveBatch.dispatch files (typed h) c =
      if 0 < c.whole ∧ c.source ≠ c.destination then
        some [⟨c.asset,.transfer c.source c.destination (c.whole.toNat * 10^28)⟩]
      else some [] := by
  rw [CodeMoveBatch.dispatched ok,CodeMoveDecode.proposal]
  by_cases active : 0 < c.whole ∧ c.source ≠ c.destination
  · rw [ite_eq_left active]
    have send : outcome (typed h) c = .send := by
      rw [send_iff,kind]
      exact ⟨active.1,active.2,by
        change (convert c.whole).isSome = true
        rw [exact,ite_eq_left ⟨(input.mp arg).1,Int.le_of_lt active.1⟩]; rfl⟩
    rw [send,scaled (sound h) kind send]
  · rw [ite_eq_right active]
    have skip : outcome (typed h) c = .skip := by
      rw [skip_iff,kind]
      by_cases pos : 0 < c.whole
      · exact Or.inr (Decidable.byContradiction fun ne => active ⟨pos,ne⟩)
      · exact Or.inl (by omega)
    rw [skip]

end SoraSwap.CodeMoveConversion
