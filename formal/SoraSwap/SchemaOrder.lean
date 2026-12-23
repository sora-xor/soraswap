/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EntrySchema

/-! The framed schema distinguishes all supported ABI keys, kinds and positions before hashing. After hashing, equality leaves the explicit digest and marker alternatives. -/
namespace SoraSwap.SchemaOrder

open AssetABI (Param Kind)
open EntrySchema (entry leaf hash encode Small code node material)
open CompactField (vector pack)
open ClientEcho (utf8)

variable {ps qs : List Param} {p q : Param}

private theorem name_eq {x y : String} (same : utf8 x = utf8 y) : x = y := by
  have recover (s : String) : String.fromUTF8? ⟨(utf8 s).toArray⟩ = some s := by
    simp [utf8,String.fromUTF8?]
    exact s.isValidUTF8
  exact Option.some.inj (by rw [← recover x,same,recover])

def tail (k : Kind) := pack (pack (vector [node (code k)]))

theorem read (k : Kind) :
    NoritoChecksum.read ((tail k).drop 16) = code k := by
  cases k <;> decide +kernel

theorem one (a : (utf8 p.key).length ≤ 25) (b : (utf8 q.key).length ≤ 25)
    (eq : entry p = entry q) : p = q := by
  have left := CompactField.short (utf8 p.key)
  have right := CompactField.short (utf8 q.key)
  change pack (pack (utf8 p.key)) ++ tail p.kind = pack (pack (utf8 q.key)) ++ tail q.kind at eq
  obtain ⟨same,other⟩ := CompactField.distinct (by omega) (by omega) eq
  have key := name_eq (CompactField.injective (by omega) (by omega) same)
  have tag : code p.kind = code q.kind := by rw [← read,other,read]
  cases p with
  | mk k x =>
    cases q with
    | mk l y =>
      have values : x = y := by cases x <;> cases y <;> simp [code] at tag ⊢
      change k = l at key
      rw [key,values]

theorem ordered (a : Small ps) (b : Small qs) (same : ps.map entry = qs.map entry) :
    ps = qs := by
  induction ps generalizing qs with
  | nil => simpa using same.symm
  | cons p ps ih =>
    cases qs with
    | nil => contradiction
    | cons q qs =>
      have sub (p : Param) (ps : List Param) (ok : Small (p :: ps)) : Small ps :=
        ⟨Nat.le_of_succ_le ok.1,fun _ h => ok.2 _ (List.mem_cons_of_mem _ h)⟩
      obtain ⟨eq,rest⟩ := List.cons.inj same
      rw [one (a.2 p List.mem_cons_self) (b.2 q List.mem_cons_self) eq,
        ih (sub p ps a) (sub q qs b) rest]

theorem injective (a : Small ps) (b : Small qs) : encode ps = encode qs ↔ ps = qs := by
  constructor
  · intro eq
    obtain ⟨first,size,_⟩ := EntrySchema.sizes a
    obtain ⟨second,len,_⟩ := EntrySchema.sizes b
    have packed := EntrySchema.fixed eq
    have inner := CompactField.injective (Nat.lt_of_le_of_lt size (by decide))
      (Nat.lt_of_le_of_lt len (by decide)) packed
    exact ordered a b (CompactField.same first second inner)
  · rintro rfl; rfl

theorem different (a : Small ps) (b : Small qs) (diff : ps ≠ qs)
    (same : hash ps = hash qs) :
    material ps ≠ material qs ∧
      (PayloadHash.digest (material ps) = PayloadHash.digest (material qs) ∨
       DetachedSigning.LastBit (PayloadHash.digest (material ps)) (PayloadHash.digest (material qs))) := by
  refine ⟨?_,(PayloadHash.pair ..).mp same⟩
  intro eq
  exact diff ((injective a b).mp (List.append_cancel_left eq))

end SoraSwap.SchemaOrder
