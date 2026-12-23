/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.NoritoChecksum

/-! Stdin of the local call verifier. JSON parsing happens after this split.
The extra byte in the bounded read detects an oversized suffix. -/
namespace SoraSwap.IntentFrame

open NoritoChecksum (Bytes little read)

def Fits (json payload : Bytes) :=
  json.length ≤ 2097152 ∧ 0 < payload.length ∧ payload.length ≤ 16777216

def encode (json payload : Bytes) :=
  little 4 json.length ++ (json ++ payload)

def parse (raw : Bytes) : Option (Bytes × Bytes) :=
  let size := read (raw.take 4)
  let body := raw.drop 4
  if 4 ≤ raw.length ∧ size ≤ 2097152 ∧ size ≤ body.length then
    let payload := (body.drop size).take 16777217
    if 0 < payload.length ∧ payload.length ≤ 16777216 then
      some (body.take size, payload)
    else none
  else none

def verify (raw built : Bytes) :=
  (parse raw).bind fun pair => if built = pair.2 then some pair.1 else none

variable {j k p q raw : Bytes}

theorem header (xs : Bytes) (n : xs.length = 4) : little 4 (read xs) = xs := by
  have h := (SeedHash.exact_bytes xs.reverse).2
  rw [List.length_reverse,n] at h
  rw [little,NoritoChecksum.read,h,List.reverse_reverse]

theorem bounded (xs : Bytes) :
    (xs.take 16777217).length ≤ 16777216 ↔ xs.length ≤ 16777216 := by
  rw [List.length_take]
  omega

theorem roundtrip (ok : Fits j p) : parse (encode j p) = some (j,p) := by
  obtain ⟨size,lo,hi⟩ := ok
  have width := NoritoChecksum.length 4 j.length
  have small : j.length < 256^4 := by omega
  simp only [parse,encode,List.take_left' width,List.drop_left' width,
    NoritoChecksum.roundtrip small,size,List.take_left,List.drop_left,
    List.take_of_length_le (show p.length ≤ 16777217 by omega),lo,hi,List.length_append,width]
  simp

theorem exact : parse raw = some (j,p) ↔ Fits j p ∧ raw = encode j p := by
  constructor
  · unfold parse
    dsimp only
    split
    · rename_i ok
      obtain ⟨a,b,c⟩ := ok
      split
      · rename_i limits
        have hi := (bounded _).mp limits.2
        rw [List.take_of_length_le (Nat.le_succ_of_le hi)] at limits ⊢
        intro eq
        cases eq
        refine ⟨⟨?_,limits⟩,?_⟩
        · rw [List.length_take_of_le c]
          exact b
        · rw [encode,List.length_take_of_le c,header _ (List.length_take_of_le a),
            List.take_append_drop,List.take_append_drop]
      · simp
    · simp
  · rintro ⟨ok,rfl⟩
    exact roundtrip ok

theorem unique (a : Fits j p) (b : Fits k q) :
    encode j p = encode k q ↔ j = k ∧ p = q := by
  constructor
  · intro same
    have eq := congrArg parse same
    rw [roundtrip a,roundtrip b] at eq
    exact Prod.mk.inj (Option.some.inj eq)
  · rintro ⟨rfl,rfl⟩
    rfl

theorem accepts : verify raw p = some j ↔ Fits j p ∧ raw = encode j p := by
  rw [verify,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨a,b⟩,parsed,h⟩
    dsimp only at h
    split at h
    · rename_i eq
      cases h
      subst b
      exact exact.mp parsed
    · cases h
  · intro h
    exact ⟨(j,p),exact.mpr h,by simp⟩

theorem size (ok : j.length ≤ 2097152) (payload : Bytes) :
    read ((encode j payload).take 4) = j.length := by
  rw [encode,List.take_left' (NoritoChecksum.length ..),NoritoChecksum.roundtrip (by omega)]

theorem altered (ok : j.length ≤ 2097152) (wrong : p ≠ q) : verify (encode j q) p = none := by
  cases hit : verify (encode j q) p with
  | none => rfl
  | some k =>
    obtain ⟨full,eq⟩ := accepts.mp hit
    have same := congrArg (fun bs => read (bs.take 4)) eq
    rw [size ok,size full.1] at same
    rw [encode,encode,same] at eq
    exact False.elim (wrong (List.append_inj (List.append_cancel_left eq) same).2.symm)

theorem appended (ok : Fits j p) (extra : q ≠ []) : verify (encode j p ++ q) p = none := by
  rw [encode,List.append_assoc,List.append_assoc]
  apply altered ok.1
  intro eq
  have len := congrArg List.length eq
  rw [List.length_append] at len
  exact extra (List.length_eq_zero_iff.mp (by omega))

theorem truncated (ok : Fits j p) {n : Nat} (short : n < (encode j p).length) :
    verify ((encode j p).take n) p = none := by
  cases hit : verify ((encode j p).take n) p with
  | none => rfl
  | some k =>
    obtain ⟨full,eq⟩ := accepts.mp hit
    have same := congrArg (fun bs => read (bs.take 4)) eq
    have len := congrArg List.length eq
    rw [List.length_take_of_le (Nat.le_of_lt short)] at len
    simp only [encode,List.length_append,NoritoChecksum.length] at len short
    rw [List.take_take,Nat.min_eq_left (by omega : 4 ≤ n),size ok.1,size full.1] at same
    omega

end SoraSwap.IntentFrame
