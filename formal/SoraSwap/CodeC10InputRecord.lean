/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.NumericFrame

/-! The ABI V1 PrivateInputRecordV1 transport frame contains one
numeric frame. On this domain the two compact lengths fit in one byte.
A successful read compares the complete input with canonical bytes. -/
namespace SoraSwap.CodeC10InputRecord
open NumericScalar (Scalar Kind Valid)
open NoritoChecksum (Bytes little read field)

def tag : Kind → Nat
  | .integer => 0
  | .decimal => 1
  | .quantity => 2

def kind : Nat → Option Kind
  | 0 => some .integer
  | 1 => some .decimal
  | 2 => some .quantity
  | _ => none

def schema : Bytes :=
  [0x28,0x88,0xba,0xff,0x0c,0x07,0x53,0x63,0x79,0xcf,0xac,0xfa,0x92,0x5e,0x45,0x0e]

def fields (k : Kind) (n : Nat) : Bytes :=
  [4] ++ little 4 (tag k) ++ [(n+8).toUInt8] ++ little 8 n

def header (body : Bytes) : Bytes :=
  [0x4e,0x52,0x54,0x30,0,0] ++ schema ++ [0] ++ little 8 body.length ++ field body ++ [2]

def encode (x : Scalar) : Bytes :=
  let bs := NumericFrame.frame x
  let body := fields x.kind bs.length ++ bs
  header body ++ body

def decode (raw : Bytes) : Option Scalar := do
  if raw.length = 0 ∨ raw.length > 512 then none else
    let k ← kind (read ((raw.drop 41).take 4))
    let x ← NumericFrame.parseFrame k (raw.drop 54)
    if encode x = raw then some x else none

variable {x y : Scalar} {raw : Bytes} {k : Kind} {t : Nat}

theorem tagged (k : Kind) : kind (tag k) = some k ∧ tag k < 3 := by
  cases k <;> decide

theorem requested : kind t = some k ↔ t = tag k := by
  match t with
  | 0 | 1 | 2 => cases k <;> decide
  | _+3 => cases k <;> simp [kind,tag]

theorem width (k : Kind) (n : Nat) : (fields k n).length = 14 := by
  simp [fields,NoritoChecksum.length]

theorem size (b : Bytes) : (header b).length = 40 := by
  simp [header,schema,NoritoChecksum.field_size,NoritoChecksum.length]

theorem length (x : Scalar) : (encode x).length = 54 + (NumericFrame.frame x).length := by
  simp only [encode,List.length_append,width,size,← Nat.add_assoc]

theorem bounds (ok : Valid x) :
    (NumericFrame.frame x).length + 8 < 128 ∧
    98 ≤ (encode x).length ∧ (encode x).length ≤ 163 := by
  have hi := (NumericFrame.bounds ok).2.1
  have lo : 44 ≤ (NumericFrame.frame x).length := by
    rw [NumericFrame.frame_size,NumericFrame.body_size]
    omega
  rw [length]
  omega

theorem selector (x : Scalar) :
    kind (read (((encode x).drop 41).take 4)) = some x.kind := by
  let b := NumericFrame.frame x
  let u := fields x.kind b.length ++ b
  have skip : (encode x).drop 40 = u := List.drop_left' (size u)
  have rest : u.drop 1 = little 4 (tag x.kind) ++
      ([(b.length+8).toUInt8] ++ (little 8 b.length ++ b)) := by
    simp [u,fields,List.append_assoc]
  rw [show 41 = 40 + 1 by rfl,← List.drop_drop,skip,rest,
    List.take_left' (NoritoChecksum.length 4 _),
    NoritoChecksum.roundtrip (Nat.lt_trans (tagged x.kind).2 (by decide)),(tagged x.kind).1]

theorem inner (x : Scalar) : (encode x).drop 54 = NumericFrame.frame x := by
  rw [show 54 = 40+14 by rfl,← List.drop_drop]
  unfold encode
  simp only [List.drop_left' (size _),List.drop_left' (width _ _)]

theorem exact : decode raw = some x ↔ Valid x ∧ encode x = raw := by
  constructor
  · unfold decode
    split
    · simp
    · simp only [bind,Option.bind_eq_some_iff]
      rintro ⟨_,_,z,frame,seen⟩
      split at seen
      · cases Option.some.inj seen
        exact ⟨(NumericFrame.exact_frame.mp frame).1,by assumption⟩
      · contradiction
  · rintro ⟨ok,rfl⟩
    obtain ⟨_,lo,hi⟩ := bounds ok
    have parsed : NumericFrame.parseFrame x.kind (NumericFrame.frame x) = some x :=
      NumericFrame.exact_frame.mpr ⟨ok,rfl,rfl⟩
    unfold decode
    rw [ite_eq_right (by omega),selector,inner]
    simp only [bind,Option.bind_some,parsed,ite_true]

theorem unique (a : Valid x) (b : Valid y) : encode x = encode y ↔ x = y := by
  refine ⟨fun eq => ?_,fun eq => congrArg encode eq⟩
  exact Option.some.inj ((exact.mpr ⟨a,eq⟩).symm.trans (exact.mpr ⟨b,rfl⟩))

end SoraSwap.CodeC10InputRecord
