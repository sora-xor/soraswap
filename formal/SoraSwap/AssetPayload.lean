/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetABI

/-!
A checked inverse for compact JSON argument objects with string leaves.
A field can appear in any position, exactly once. Comparing with the
encoder rules out unquoted values and partial or trailing input. The
empty argument list is represented by an absent request payload.
-/
namespace SoraSwap.AssetPayload
open AssetABI (Signature)
open BodyCodec (Text quote unquote cut scan splitFields)

abbrev Fields := List (String × String)

def item (p : String × String) : Text := quote p.1 ++ ':' :: quote p.2

def object (ps : Fields) : Text :=
  [','].intercalate (ps.map item) ++ ['}']

def encode (ps : Fields) : Option String :=
  if ps.isEmpty then none else some (String.ofList ('{' :: object ps))

def field (s : Text) : String × String :=
  let (k,v) := cut s
  (unquote k,unquote v)

def unpack : Option String → Fields
  | none => []
  | some s => (splitFields (.outside 0) [] s.toList.tail).map field

def conforms (s : Signature) (ps : Fields) : Bool := (ps.map Prod.fst).isPerm s.keys

def read (s : Signature) (raw : Option String) : Option Fields :=
  let ps := unpack raw
  if conforms s ps && decide (encode ps = raw) then some ps else none

theorem framed {ps : Fields} {s : String} (h : encode ps = some s) : BodyCodec.framed s := by
  unfold encode at h
  split at h
  · contradiction
  cases Option.some.inj h
  apply BodyCodec.Fragment.framed
  rw [String.toList_ofList]
  have ok : ∀ p ∈ ps.map (fun p => (p.1,quote p.2)), BodyCodec.Fragment p.2 := by
    intro p mem
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    exact .string _
  have ready := BodyCodec.Fragment.object _ ok
  rw [List.map_map] at ready
  exact ready

theorem split_object (ps : Fields) :
    splitFields (.outside 0) [] (object ps) = ps.map item := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have nonempty : item p ≠ [] := by simp [item,quote]
    have seen : scan (.outside 0) (item p) = some (.outside 0) := by
      rw [item,BodyCodec.scan_append,BodyCodec.scan_quote]
      exact BodyCodec.scan_quote ..
    cases ps with
    | nil =>
      rw [object,List.map_singleton,List.intercalate_singleton,BodyCodec.scan_split seen,
        List.append_nil]
      simp [splitFields,BodyCodec.step,nonempty]
    | cons q qs =>
      have eq : object (p :: q :: qs) = item p ++ ',' :: object (q :: qs) := by
        simp [object,List.intercalate_cons_cons]
      rw [eq,BodyCodec.scan_split seen,List.append_nil]
      simp [splitFields,BodyCodec.step,nonempty,ih]

private theorem read_object (ps : Fields) (ok : ∀ p ∈ ps, ':' ∉ quote p.1) :
    (splitFields (.outside 0) [] (object ps)).map field = ps := by
  rw [split_object,List.map_map]
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id ps)
  intro p mem
  simp only [Function.comp_apply,field,item,BodyCodec.cut_append _ _ (ok _ mem),
    BodyCodec.unquote_quote,id_eq]

variable {s : Signature} {ps : Fields} {raw : Option String}

theorem round_trip (keys : ∀ k ∈ s.keys, ':' ∉ quote k)
    (shape : List.Perm (ps.map Prod.fst) s.keys) : unpack (encode ps) = ps := by
  have safe : ∀ p ∈ ps, ':' ∉ quote p.1 :=
    fun p seen => keys _ (shape.mem_iff.mp (List.mem_map.mpr ⟨p,seen,rfl⟩))
  cases ps with
  | nil => rfl
  | cons p ps =>
    simp only [encode,List.isEmpty_cons,Bool.false_eq_true,ite_false,unpack,
      String.toList_ofList,List.tail_cons,read_object _ safe]

theorem read_iff (keys : ∀ k ∈ s.keys, ':' ∉ quote k) :
    read s raw = some ps ↔ List.Perm (ps.map Prod.fst) s.keys ∧ encode ps = raw := by
  constructor
  · simp only [read,conforms,Bool.and_eq_true,List.isPerm_iff,decide_eq_true_eq]
    split
    · intro h
      obtain rfl := Option.some.inj h
      assumption
    · intro h; contradiction
  · rintro ⟨shape,rfl⟩
    rw [read,round_trip keys shape]
    simp [conforms,List.isPerm_iff,shape]

theorem exact_fields (valid : s.keys.Nodup) (keys : ∀ k ∈ s.keys, ':' ∉ quote k)
    (ok : read s raw = some ps) :
    (ps.map Prod.fst).Nodup ∧ (∀ k, (∃ v, (k,v) ∈ ps) ↔ k ∈ s.keys) ∧
    (raw = none ↔ s.params = []) := by
  obtain ⟨shape,rfl⟩ := (read_iff keys).mp ok
  refine ⟨shape.nodup_iff.mpr valid,fun k => ?_,?_⟩
  · rw [← shape.mem_iff,List.mem_map]
    constructor
    · rintro ⟨v,mem⟩; exact ⟨(k,v),mem,rfl⟩
    · rintro ⟨⟨_,v⟩,mem,rfl⟩; exact ⟨v,mem⟩
  · have len := shape.length_eq
    simp only [Signature.keys,List.length_map] at len
    cases ps <;> cases h : s.params <;> simp [h,encode] at len ⊢

theorem lookup {k v : String} (valid : s.keys.Nodup) (keys : ∀ k ∈ s.keys, ':' ∉ quote k)
    (ok : read s raw = some ps) : ps.lookup k = some v ↔ (k,v) ∈ ps := by
  have distinct := (exact_fields valid keys ok).1
  clear ok
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp distinct
    obtain ⟨a,b⟩ := p
    by_cases h : k = a
    · subst a
      have absent : (k,v) ∉ ps := fun mem => fresh (List.mem_map.mpr ⟨_,mem,rfl⟩)
      simp [List.lookup,absent,eq_comm]
    · simp [List.lookup,h,beq_eq_false_iff_ne.mpr h,ih nodup]

end SoraSwap.AssetPayload
