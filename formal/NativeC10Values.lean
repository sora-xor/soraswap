/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Compact
import SoraSwap.ClientEcho

/-!
Canonical scalar and sequence readers for the signed registration projection.
Counted sequences use unsigned little-endian 64-bit counts. Their elements
and the payloads of Some use compact lengths. No recursive walk is started
from a sequence count larger than the remaining byte count.
-/
namespace SoraSwap.NativeC10Values
open NoritoChecksum (Bytes little read)
open NativeC10Compact (sizeOK pack split Fits fields parse vector)
open ClientEcho (utf8)

def unpack (raw : Bytes) : Option Bytes :=
  let value := (split raw).1
  if sizeOK value ∧ pack value = raw then some value else none

def string (raw : Bytes) : Option String := do
  let payload ← unpack raw
  let s ← String.fromUTF8? ⟨payload.toArray⟩
  guard (utf8 s = payload)
  return s

def present (bs : Bytes) := 1 :: pack bs

def require : Bytes → Option Bytes
  | 1 :: rest => unpack rest
  | _ => none

def number (width : Nat) (bs : Bytes) : Option Nat := do
  let raw ← require bs
  let n := read raw
  guard (n < 256^width ∧ little width n = raw)
  return n

def hash (bs : Bytes) : Option Nat := do
  let n ← number 32 bs
  guard (n / 256^31 % 2 = 1)
  return n

def sequence (bs : Bytes) : Option (List Bytes) :=
  let front := bs.take 8
  let tail := bs.drop 8
  let n := read front
  if n < 256^8 ∧ little 8 n = front ∧ n ≤ tail.length then parse n tail else none

variable {raw a : Bytes} {s : String} {width n : Nat} {xs : List Bytes}

theorem unpacked : unpack raw = some a ↔ sizeOK a ∧ pack a = raw := by
  unfold unpack
  dsimp only
  constructor
  · split
    · rename_i ok
      intro eq
      cases Option.some.inj eq
      exact ok
    · simp
  · rintro ⟨ok,rfl⟩
    have back := NativeC10Compact.separated ok []
    simp only [List.append_nil] at back
    simp [back,ok]

theorem text : string raw = some s ↔ sizeOK (utf8 s) ∧ pack (utf8 s) = raw := by
  constructor
  · intro h
    obtain ⟨bs,ok,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,check,h⟩ := Option.bind_eq_some_iff.mp h
    have eq : utf8 t = bs := by
      by_cases ok : utf8 t = bs
      · exact ok
      · simp [guard,ok] at check
    cases Option.some.inj h
    rw [eq]
    exact unpacked.mp ok
  · rintro ⟨ok,rfl⟩
    have found : String.fromUTF8? ⟨(utf8 s).toArray⟩ = some s := by
      simp [utf8,String.fromUTF8?]
      exact s.isValidUTF8
    simp [string,guard,unpacked.mpr ⟨ok,rfl⟩,found]

theorem required : require raw = some a ↔ sizeOK a ∧ present a = raw := by
  cases raw with
  | nil => simp [require,present]
  | cons b tail =>
    by_cases first : b = 1
    · simp [first,require,unpacked,present]
    · simp [require,first,present,Ne.symm first]

theorem numeric (bound : width < 256^8) :
    number width raw = some n ↔ n < 256^width ∧ present (little width n) = raw := by
  constructor
  · intro h
    obtain ⟨bs,hit,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,bound,h⟩ := Option.bind_eq_some_iff.mp h
    have ok : read bs < 256^width ∧ little width (read bs) = bs := by
      by_cases valid : read bs < 256^width ∧ little width (read bs) = bs
      · exact valid
      · simp [guard,valid] at bound
    cases Option.some.inj h
    exact ⟨ok.1,by rw [ok.2]; exact (required.mp hit).2⟩
  · rintro ⟨ok,rfl⟩
    have small : sizeOK (little width n) := by
      unfold sizeOK
      rw [NoritoChecksum.length]
      exact bound
    simp [number,guard,required.mpr ⟨small,rfl⟩,NoritoChecksum.roundtrip ok,ok]

theorem digest :
    hash raw = some n ↔ (n < 256^32 ∧ present (little 32 n) = raw) ∧ n / 256^31 % 2 = 1 := by
  simp only [hash,Option.bind_eq_bind,Option.bind_eq_some_iff,numeric (by decide : 32 < 256^8)]
  constructor
  · rintro ⟨m,hit,h⟩
    simp only [guard] at h
    split at h
    · rename_i ok
      have eq : m = n := Option.some.inj h.choose_spec.2
      subst m
      exact ⟨hit,ok⟩
    · simp at h
  · rintro ⟨hit,ok⟩
    exact ⟨n,hit,by simp [guard,ok]⟩

theorem enough (parts : List Bytes) : parts.length ≤ (fields parts).length := by
  induction parts with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have one : 0 < (pack a).length := by
      unfold pack
      rw [NativeC10Compact.prefixBytes]
      split <;> simp
    rw [show fields (a::xs) = pack a ++ fields xs by simp [fields]]
    simp only [List.length_append,List.length_cons]
    omega

theorem counted : sequence raw = some xs ↔
    xs.length < 256^8 ∧ Fits xs ∧ vector xs = raw := by
  constructor
  · intro h
    unfold sequence at h
    dsimp only at h
    split at h
    · rename_i seen
      obtain ⟨len,ok,tail⟩ := NativeC10Compact.exact.mp h
      exact ⟨len.symm ▸ seen.1,ok,by rw [vector,len,seen.2.1,tail,List.take_append_drop]⟩
    · simp at h
  · rintro ⟨len,ok,rfl⟩
    simp only [sequence,vector,List.take_left' (NoritoChecksum.length ..),
      List.drop_left' (NoritoChecksum.length ..),NoritoChecksum.roundtrip len,len,enough,
      and_self,ite_true]
    exact NativeC10Compact.exact.mpr ⟨rfl,ok,rfl⟩

end SoraSwap.NativeC10Values
