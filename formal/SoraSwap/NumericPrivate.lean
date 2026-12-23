/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.NumericPointer
import SoraSwap.CodeC10InputHost

/-! Structured private inputs. A legal V1 payload for each of the
three nominal kinds is short enough for both compact field lengths
to use one byte. Reject oversized fields before interpreting a payload.
Only acceptance and the returned value are observable here. -/
namespace SoraSwap.NumericPrivate
open NumericScalar (Kind Scalar Valid)
open NumericFrame (frame envelope)
open NumericWire (word expect)
open CodeC10InputRecord (schema fields header tag kind encode)
open CodeC10InputTransport (Packet)
open NoritoChecksum (Bytes little)

def unpack (k : Kind) (raw : Bytes) : Option Bytes := do
  let content ← NumericWire.check schema 2 512 raw
  let a ← expect [4] content
  let (discriminant,b) ← word 4 a
  if discriminant ≠ tag k then none else
    let (field,c) ← word 1 b
    if field ≥ 128 then none else
      let (n,payload) ← word 8 c
      if n + 8 = field ∧ n = payload.length then some payload else none

def decode (k : Kind) (raw : Bytes) : Option Scalar := do
  let payload ← unpack k raw
  NumericStage.decode k payload

def select (rs : Packet) (index nominal : Nat) : Option Scalar := do
  let k ← kind nominal
  let raw ← rs[index]?
  decode k raw

variable {bs raw : Bytes} {x : Scalar} {k : Kind} {i t : Nat} {rs : Packet}

theorem unpacked : unpack k raw = some bs ↔
    bs.length + 8 < 128 ∧
    raw = header (fields k bs.length ++ bs) ++ (fields k bs.length ++ bs) := by
  have wordOne (n : Nat) : little 1 n = [n.toUInt8] := by rfl
  have size : schema.length = 16 := rfl
  simp only [unpack,bind,Option.bind_eq_some_iff,Prod.exists,
    NumericWire.accepted size (by decide : 512 < 256^8),NumericWire.expected,NumericWire.consumed]
  constructor
  · rintro ⟨content,⟨_,h⟩,a,ha,d,b,⟨_,hb⟩,ok⟩
    split at ok
    · contradiction
    · rename_i tagEq
      simp only [Option.bind_eq_some_iff,Prod.exists,NumericWire.consumed] at ok
      obtain ⟨len,c,⟨_,hc⟩,ok⟩ := ok
      split at ok
      · contradiction
      · rename_i small
        simp only [Option.bind_eq_some_iff,Prod.exists,NumericWire.consumed] at ok
        obtain ⟨n,p,⟨_,hp⟩,check⟩ := ok
        split at check
        · rename_i same
          cases check
          have eq : content = fields k bs.length ++ bs := by
            rw [ha,hb,hc,hp,Classical.byContradiction tagEq,same.2,← same.1,same.2,wordOne]
            simp [fields,List.append_assoc]
          exact ⟨by omega,by rw [h,eq]; rfl⟩
        · contradiction
  · rintro ⟨small,rfl⟩
    let endBytes := little 8 bs.length ++ bs
    let payload := little 1 (bs.length + 8) ++ endBytes
    let rest := little 4 (tag k) ++ payload
    have tagSmall := (CodeC10InputRecord.tagged k).2
    have len : 40 + (fields k bs.length ++ bs).length ≤ 512 := by
      rw [List.length_append,CodeC10InputRecord.width]
      omega
    refine ⟨_,⟨len,rfl⟩,rest,?_,tag k,payload,⟨by omega,rfl⟩,?_⟩
    · simp [fields,rest,payload,endBytes,wordOne,List.append_assoc]
    · rw [ite_eq_right (by simp)]
      simp only [Option.bind_eq_some_iff,Prod.exists,NumericWire.consumed]
      refine ⟨bs.length + 8,endBytes,⟨by omega,rfl⟩,?_⟩
      rw [ite_eq_right (by omega)]
      simp only [Option.bind_eq_some_iff,Prod.exists,NumericWire.consumed]
      exact ⟨_,bs,⟨by omega,rfl⟩,ite_eq_left ⟨rfl,rfl⟩⟩

theorem exact : decode k raw = some x ↔ Valid x ∧ x.kind = k ∧ encode x = raw := by
  simp only [decode,bind,Option.bind_eq_some_iff,unpacked,NumericStage.exact]
  constructor
  · rintro ⟨_,⟨_,h⟩,ok,rfl,rfl⟩
    exact ⟨ok,rfl,h.symm⟩
  · rintro ⟨ok,rfl,rfl⟩
    exact ⟨frame x,⟨(CodeC10InputRecord.bounds ok).1,rfl⟩,ok,rfl,rfl⟩

theorem same (k : Kind) (raw : Bytes) :
    decode k raw = (CodeC10InputRecord.decode raw).filter (fun x => decide (x.kind = k)) := by
  apply Option.ext
  intro x
  rw [exact,Option.filter_eq_some_iff,CodeC10InputRecord.exact,decide_eq_true_eq]
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

theorem selected (rs : Packet) (i t : Nat) : select rs i t = CodeC10InputTransport.read rs i t := by
  apply Option.ext
  intro x
  simp only [select,bind,Option.bind_eq_some_iff,CodeC10InputRecord.requested,exact,
    CodeC10InputTransport.selected]
  constructor
  · rintro ⟨_,ht,_,row,ok,rfl,rfl⟩
    exact ⟨row,ht,ok⟩
  · rintro ⟨row,rfl,ok⟩
    exact ⟨x.kind,rfl,_,row,ok,rfl,rfl⟩

theorem stored (ok : select rs i t = some x) :
    Valid x ∧ rs[i]? = some (encode x) ∧ t = tag x.kind ∧
      NumericPointer.parse (envelope x) = some x := by
  rw [selected,CodeC10InputTransport.selected] at ok
  exact ⟨ok.2.2,ok.1,ok.2.1,NumericPointer.exact.mpr ⟨ok.2.2,rfl⟩⟩

end SoraSwap.NumericPrivate
