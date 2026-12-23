/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Region
import SoraSwap.MixedAtom

/-! Read an installed argument envelope from byte memory. The length
field is big-endian and excludes the seven header bytes and 32 hash
bytes. Check the bound before reading the full record. -/
namespace SoraSwap.CodeC10ArgumentBytes
open CodeC10Region (Memory)
open NoritoChecksum (Bytes)
open PointerEnvelope (Fits wrap parse)

def slice (m : Memory) (a count : Nat) : Bytes :=
  (List.range count).map fun i => ⟨m (a+i)⟩

def envelope (m : Memory) (a : Nat) : Option Bytes :=
  let total := 39 + SeedHash.decode (slice m (a+3) 4)
  if total ≤ 336 then
    let raw := slice m a total
    (parse raw).map fun _ => raw
  else none

variable {m n : Memory} {a count i : Nat} {bs raw : Bytes} {tag : Nat}

theorem length (m : Memory) (a count : Nat) : (slice m a count).length = count := by
  simp [slice]

theorem atIndex (m : Memory) (a : Nat) (lt : i < count) :
    (slice m a count)[i]? = some ⟨m (a+i)⟩ := by
  rw [List.getElem?_eq_getElem (by rwa [length])]
  simp only [slice,List.getElem_map,List.getElem_range]

theorem subrange (m : Memory) (a total offset count : Nat) (fits : offset+count ≤ total) :
    ((slice m a total).drop offset).take count = slice m (a+offset) count := by
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,length]
    omega
  intro i _ _
  simp only [slice,List.getElem_take,List.getElem_drop,List.getElem_map,List.getElem_range,
    Nat.add_assoc]

theorem accepted (parsed : parse raw = some (tag,bs)) (bound : raw.length ≤ 336)
    (atMem : slice m a raw.length = raw) : envelope m a = some raw := by
  have size : raw.length = 39 + bs.length := by
    rw [← (PointerEnvelope.exact.mp parsed).2,PointerEnvelope.length]
  have len := (PointerEnvelope.checked parsed).2.1
  have location := subrange m a raw.length 3 4 (by omega)
  rw [atMem] at location
  simp only [envelope,← location,len,← size,ite_eq_left bound,atMem,parsed,Option.map_some]

theorem wrapped (fits : Fits tag bs) (bound : 39 + bs.length ≤ 336)
    (atMem : slice m a (39 + bs.length) = wrap tag bs) :
    envelope m a = some (wrap tag bs) := by
  apply accepted (PointerEnvelope.exact.mpr ⟨fits,rfl⟩)
  · rwa [PointerEnvelope.length]
  · rwa [PointerEnvelope.length]

theorem checked : envelope m a = some raw ↔
    raw.length ≤ 336 ∧ slice m a raw.length = raw ∧
    ∃ t payload, parse raw = some (t,payload) := by
  constructor
  · intro h
    simp only [envelope] at h
    split at h
    · rename_i bound
      obtain ⟨⟨t,payload⟩,parsed,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [length]
      exact ⟨bound,rfl,t,payload,parsed⟩
    · contradiction
  · rintro ⟨bound,atMem,t,payload,parsed⟩
    exact accepted parsed bound atMem

variable {p : IdSyntax.Profile} {d : UInt16} {v : AssetValues.Value}

theorem framed (h : MixedAtom.Verified p d v raw) :
    ∃ t payload, parse raw = some (t,payload) := by
  cases kind : NumericRecord.numeric v.kind with
  | some k =>
    obtain ⟨x,valid,_,_,eq,_⟩ := h.scalar k kind
    exact ⟨_,_,PointerEnvelope.exact.mpr ⟨NumericFrame.fits valid,eq⟩⟩
  | none =>
    obtain ⟨k,typed⟩ := MixedAtom.alternate.mp kind
    obtain ⟨x,valid,_,_,_,eq,_⟩ := h.literal k typed
    exact ⟨_,_,PointerEnvelope.exact.mpr ⟨IdentifierFrame.fits valid,eq⟩⟩

theorem exact (h : MixedAtom.Verified p d v raw) (atMem : slice m a raw.length = raw) :
    envelope m a = some raw :=
  checked.mpr ⟨h.bound,atMem,framed h⟩

theorem positive (h : MixedAtom.Verified p d v raw) : 0 < raw.length := by
  obtain ⟨t,payload,parsed⟩ := framed h
  rw [← (PointerEnvelope.exact.mp parsed).2,PointerEnvelope.length]
  omega

theorem byteAt (ok : envelope m a = some raw) (lt : i < raw.length) :
    raw[i]? = some ⟨m (a+i)⟩ := by
  have found := atIndex m a lt
  rwa [(checked.mp ok).2.1] at found

/-- Outside bytes may vary even when the next argument is adjacent. -/
theorem unchanged (ok : envelope m a = some raw)
    (same : ∀ j, a ≤ j → j < a+raw.length → m j = n j) :
    envelope n a = some raw := by
  obtain ⟨bound,atMem,valid⟩ := checked.mp ok
  refine checked.mpr ⟨bound,Eq.trans ?_ atMem,valid⟩
  apply List.map_congr_left
  intro k mem
  have lt := List.mem_range.mp mem
  rw [same _ (by omega) (by omega)]

end SoraSwap.CodeC10ArgumentBytes
