/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.NumericScalar
import SoraSwap.NoritoChecksum

/-! Canonical compact bare Quantity in the keyed World tables. The
ledger counts units of 10⁻²⁸. A stored zero and absence have different
encodings, even when both project to a zero balance. -/
namespace SoraSwap.KeyedQuantity
open NumericScalar (Scalar Valid units)
open NoritoChecksum (little read Bytes)

def encode (x : Scalar) :=
  let mantissa := Mantissa.encode x.m
  [(4 + mantissa.length).toUInt8] ++ (little 4 mantissa.length ++
    (mantissa ++ ([4] ++ little 4 x.scale)))

def extract (raw : Bytes) : Scalar :=
  let n := read ((raw.drop 1).take 4)
  let body := (raw.drop 1).drop 4
  ⟨.quantity,Mantissa.decode (body.take n),read ((body.drop n).drop 1)⟩

def parse (raw : Bytes) : Option Scalar :=
  let x := extract raw
  if Valid x ∧ encode x = raw then some x else none

def quantity (raw : Bytes) := (parse raw).map fun x => (units x).toNat

def balance : Option Bytes → Option Nat
  | none => some 0
  | some raw => quantity raw

variable {x y : Scalar} {raw : Bytes} {q : Nat}

theorem inverse (ok : Valid x) (kind : x.kind = .quantity) : extract (encode x) = x := by
  have bound : (Mantissa.encode x.m).length < 256^4 :=
    Nat.lt_of_le_of_lt (Mantissa.length ok.1) (by decide)
  have scale : x.scale < 256^4 := Nat.lt_of_le_of_lt ok.2.1 (by decide)
  simp only [extract,encode,List.drop_one,List.tail_cons,List.cons_append,List.nil_append,
    List.take_left' (NoritoChecksum.length 4 _),List.drop_left' (NoritoChecksum.length 4 _),
    NoritoChecksum.roundtrip bound,NoritoChecksum.roundtrip scale,List.take_left,List.drop_left,
    Mantissa.inverse]
  exact congrArg (fun k => Scalar.mk k x.m x.scale) kind.symm

theorem exact : parse raw = some x ↔ Valid x ∧ x.kind = .quantity ∧ encode x = raw := by
  constructor
  · unfold parse
    dsimp only
    split
    · rename_i hit
      intro yes
      cases Option.some.inj yes
      exact ⟨hit.1,rfl,hit.2⟩
    · intro no; contradiction
  · rintro ⟨valid,kind,rfl⟩
    simp only [parse,inverse valid kind,valid,and_self,ite_true,eq_self]

theorem amount : quantity raw = some q ↔
    ∃ x, Valid x ∧ x.kind = .quantity ∧ encode x = raw ∧ (units x).toNat = q := by
  simp only [quantity,Option.map_eq_some_iff,exact,and_assoc]

theorem unique {a b : Bytes} (left : quantity a = some q) (right : quantity b = some q) : a = b := by
  obtain ⟨x,vx,kx,rfl,ax⟩ := amount.mp left
  obtain ⟨y,vy,ky,rfl,ay⟩ := amount.mp right
  have same : NumericScalar.value x = NumericScalar.value y := by
    simp only [NumericScalar.value,kx,ky,ax,ay]
  exact congrArg encode (NumericScalar.unique vx vy same)

end SoraSwap.KeyedQuantity
