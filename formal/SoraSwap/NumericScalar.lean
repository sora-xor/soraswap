/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Mantissa
import SoraSwap.AssetValues

/-! The canonical asset scalar carries its unscaled signed mantissa and the fractional digit count. Only the ledger value uses 10⁻²⁸ units. -/
namespace SoraSwap.NumericScalar

set_option exponentiation.threshold 512
set_option maxRecDepth 4096

open AssetValues (Value parse)
open AssetNumber (Fits parts integer_exact decimal_exact quantity_exact)

inductive Kind where
  | integer
  | decimal
  | quantity
  deriving DecidableEq, Repr

def Kind.abi : Kind → AssetABI.Kind
  | .integer => .integer
  | .decimal => .decimal
  | .quantity => .quantity

structure Scalar where
  kind : Kind
  m : Int
  scale : Nat
  deriving DecidableEq, Repr

def units (x : Scalar) := x.m * 10 ^ (28 - x.scale)

def value (x : Scalar) : Value :=
  match x.kind with
  | .integer => .integer x.m
  | .decimal => .decimal (units x)
  | .quantity => .quantity (units x).toNat

def recover : Kind → String → Option Scalar
  | .integer, s => (AssetNumber.integer s).map fun m => ⟨.integer,m,0⟩
  | .decimal, s => (parts s).map fun p => ⟨.decimal,p.1,p.2⟩
  | .quantity, s => (parts s).map fun p => ⟨.quantity,p.1,p.2⟩

def Valid (x : Scalar) :=
  Fits x.m ∧ x.scale ≤ 28 ∧ (x.kind = .integer → x.scale = 0) ∧
  (x.kind = .quantity → 0 ≤ x.m) ∧ recover x.kind (value x).text = some x

instance (x : Scalar) : Decidable (Valid x) := by
  unfold Valid
  infer_instance

variable {s : String} {v : Value} {k : Kind} {x y : Scalar}

theorem typed (x : Scalar) : (value x).kind = x.kind.abi := by
  cases x with | mk k m d => cases k <;> rfl

theorem forward (ok : parse s k.abi = some v) :
    ∃ x, Valid x ∧ x.kind = k ∧ value x = v ∧ recover k s = some x := by
  cases k with
  | integer =>
    obtain ⟨m,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨fit,rfl⟩ := integer_exact.mp h
    have r : recover .integer m.repr = some ⟨.integer,m,0⟩ := by rw [recover,h]; rfl
    exact ⟨_,⟨fit,by simp,fun _ => rfl,by simp,r⟩,rfl,rfl,r⟩
  | decimal =>
    obtain ⟨z,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨⟨m,d,p,fit,size,rfl⟩,rfl⟩ := decimal_exact.mp h
    have r : recover .decimal (AssetNumber.render (m * 10 ^ (28-d))) = some ⟨.decimal,m,d⟩ := by
      rw [recover,p]; rfl
    exact ⟨_,⟨fit,size,by simp,by simp,r⟩,rfl,rfl,r⟩
  | quantity =>
    obtain ⟨q,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨m,d,p,bound,size,rfl,rfl⟩ := quantity_exact h
    have fit : Fits (m : Int) := ⟨by omega,Int.ofNat_lt.mpr bound⟩
    have r : recover .quantity (AssetNumber.magnitude (m * 10 ^ (28-d))) =
        some ⟨.quantity,m,d⟩ := by rw [recover,p]; rfl
    have eq : value ⟨.quantity,m,d⟩ = .quantity (m * 10 ^ (28-d)) := by
      have h : ((m * 10 ^ (28-d) : Nat) : Int) = (m : Int) * 10^(28-d) := by simp
      simp only [value,units,← h,Int.toNat_natCast]
    refine ⟨_,⟨fit,size,by simp,by simp,?_⟩,rfl,eq,r⟩
    rw [eq]
    exact r

theorem backward (ok : Valid x) : parse (value x).text x.kind.abi = some (value x) := by
  rcases x with ⟨k,m,d⟩
  obtain ⟨fit,size,_,pos,r⟩ := ok
  cases k with
  | integer =>
    exact Option.map_eq_some_iff.mpr ⟨_,integer_exact.mpr ⟨fit,rfl⟩,rfl⟩
  | decimal =>
    obtain ⟨⟨a,b⟩,p,eq⟩ := Option.map_eq_some_iff.mp r
    cases eq
    exact Option.map_eq_some_iff.mpr
      ⟨_,decimal_exact.mpr ⟨⟨_,_,p,fit,size,rfl⟩,rfl⟩,rfl⟩
  | quantity =>
    obtain ⟨⟨a,b⟩,p,eq⟩ := Option.map_eq_some_iff.mp r
    cases eq
    have nonneg : 0 ≤ a * 10^(28-b) := Int.mul_nonneg (pos rfl) (by exact Int.pow_nonneg (by decide : (0 : Int) ≤ 10))
    have eq := Int.toNat_of_nonneg nonneg
    refine Option.map_eq_some_iff.mpr ⟨(a * 10^(28-b)).toNat,AssetNumber.quantity_decimal.mpr
      (decimal_exact.mpr ⟨⟨_,_,p,fit,size,eq⟩,?_⟩),rfl⟩
    change AssetNumber.render (Int.ofNat (a * 10^(28-b)).toNat) = AssetNumber.magnitude _
    exact ite_eq_left (Int.natCast_nonneg _)

theorem exact : parse s k.abi = some v ↔
    ∃ x, Valid x ∧ x.kind = k ∧ value x = v ∧ (value x).text = s := by
  constructor
  · intro ok
    obtain ⟨x,h,rfl,rfl,_⟩ := forward ok
    exact ⟨_,h,rfl,rfl,(AssetValues.canonical ok).2⟩
  · rintro ⟨x,h,rfl,rfl,rfl⟩; exact backward h

theorem unique (a : Valid x) (b : Valid y) (eq : value x = value y) : x = y := by
  have h := congrArg Value.kind eq
  rw [typed,typed] at h
  have k : x.kind = y.kind := by
    cases hx : x.kind <;> cases hy : y.kind <;> simp [hx,hy,Kind.abi] at h ⊢
  have r := a.2.2.2.2
  rw [eq,k,b.2.2.2.2] at r
  exact (Option.some.inj r).symm

end SoraSwap.NumericScalar
