/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrivateRecord

/-!
Ed25519 specialization of the native private-key file parser. The
underlying decoder may also understand alternate key representations.
Re-encoding after parsing excludes every noncanonical file. The proof
needs only the behavior of the decoder on canonical spellings.
-/
namespace SoraSwap.PrivateAdmission

open SigningFiles (Bytes)
open SigningBoundary (Seed)
open PrivateRecord (chars utf8 text wire Nonzero)

abbrev Decoder := String → Option Seed

def Canonical (decode : Decoder) : Prop :=
  ∀ k, decode (text k) = some k ↔ Nonzero k

def bare (s : String) : Option Seed :=
  (SigningKeys.Projection.parse .secret s).filter fun k => !(k.val.all (· == 0))

def trim (s : String) :=
  if s.toList.getLast? = some '\n' then String.ofList s.toList.dropLast else s

def maximum : Nat := 10 * 1024

inductive Error where
  | oversized | encoding | line | key
  deriving DecidableEq

def normalized (decode : Decoder) (s : String) :=
  (decode s).filter fun k => text k == s

def inspect (decode : Decoder) (raw : Bytes) : Except Error Seed :=
  if raw.length > maximum then .error .oversized else
  match chars raw with
  | none => .error .encoding
  | some s =>
    let t := trim s
    if t.toList = [] ∨ '\n' ∈ t.toList ∨ '\r' ∈ t.toList then .error .line else
    match normalized decode t with
    | none => .error .key
    | some k => .ok k

def read (raw : Bytes) := (inspect bare raw).toOption

variable {decode : Decoder} {k : Seed} {raw : Bytes} {s : String}

theorem canonical : Canonical bare := by
  intro k
  simp [bare,text,SigningKeys.parse_encode,Nonzero,List.all_eq_false]

theorem normalized_iff (codec : Canonical decode) :
    normalized decode s = some k ↔ Nonzero k ∧ s = text k := by
  rw [normalized, Option.filter_eq_some_iff]
  constructor
  · rintro ⟨found,ok⟩
    have eq : text k = s := beq_iff_eq.mp ok
    exact ⟨(codec k).mp (by rw [eq]; exact found),eq.symm⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨(codec k).mpr ok,by simp⟩

theorem canonical_only (codec : Canonical decode) : normalized decode = normalized bare := by
  funext s
  cases hd : normalized decode s with
  | none =>
    cases hb : normalized bare s with
    | none => rfl
    | some k =>
      have eq := (normalized_iff codec).mpr ((normalized_iff canonical).mp hb)
      exact hd.symm.trans eq
  | some k =>
    exact ((normalized_iff canonical).mpr ((normalized_iff codec).mp hd)).symm

theorem trim_iff : trim s = text k ↔ s = text k ∨ s = text k ++ "\n" := by
  constructor
  · unfold trim
    split
    · rename_i last
      obtain ⟨xs,eq⟩ := List.getLast?_eq_some_iff.mp last
      rw [eq,List.dropLast_concat]
      intro h
      right
      rw [← h,← String.ofList_toList (s := s),eq,String.ofList_append]
    · exact Or.inl
  · rintro (rfl | rfl)
    · exact ite_eq_right fun hit =>
        (PrivateRecord.line_free k).2.1 (List.mem_of_getLast? hit)
    · simp [trim]

theorem framing (ok : trim s = text k) :
    (trim s).toList ≠ [] ∧ '\n' ∉ (trim s).toList ∧ '\r' ∉ (trim s).toList :=
  ok.symm ▸ PrivateRecord.line_free k

theorem inspect_iff (codec : Canonical decode) :
    inspect decode raw = .ok k ↔ Nonzero k ∧ ∃ lf, raw = wire k lf := by
  constructor
  · unfold inspect
    split
    · simp
    cases h : chars raw with
    | none => simp
    | some s =>
      dsimp only
      split
      · simp
      cases key : normalized decode (trim s) with
      | none => simp
      | some j =>
        intro hit
        cases hit
        obtain ⟨ok,same⟩ := (normalized_iff codec).mp key
        refine ⟨ok,?_⟩
        have eq := PrivateRecord.chars_iff.mp h
        rcases trim_iff.mp same with rfl | rfl
        · exact ⟨false,by rw [eq,PrivateRecord.wire_eq]; simp⟩
        · exact ⟨true,by rw [eq,PrivateRecord.wire_eq]; rfl⟩
  · rintro ⟨ok,lf,rfl⟩
    let v := text k ++ if lf then "\n" else ""
    have size : ¬ (wire k lf).length > maximum := by
      rw [PrivateRecord.size]; cases lf <;> decide
    have ch : chars (wire k lf) = some v := PrivateRecord.chars_iff.mpr (PrivateRecord.wire_eq k lf)
    have line : trim v = text k := trim_iff.mpr (by cases lf <;> simp [v])
    have found := (normalized_iff codec).mpr (And.intro ok line)
    simp [inspect,size,ch,found,framing line]

theorem read_iff : read raw = some k ↔ Nonzero k ∧ ∃ lf, raw = wire k lf := by
  rw [← inspect_iff canonical]
  unfold read
  cases inspect bare raw <;> simp [Except.toOption]

theorem independent (codec : Canonical decode) (raw : Bytes) :
    inspect decode raw = inspect bare raw := by
  unfold inspect
  rw [canonical_only codec]

theorem admitted (ok : Nonzero k) (lf : Bool) : read (wire k lf) = some k :=
  read_iff.mpr ⟨ok,lf,rfl⟩

theorem bad_size (size : raw.length ≠ 70 ∧ raw.length ≠ 71) : read raw = none := by
  cases h : read raw with
  | none => rfl
  | some k =>
    obtain ⟨_,lf,rfl⟩ := read_iff.mp h
    rw [PrivateRecord.size] at size
    cases lf <;> simp at size

theorem no_zero (zero : ¬ Nonzero k) (lf : Bool) : read (wire k lf) = none := by
  cases h : read (wire k lf) with
  | none => rfl
  | some j =>
    obtain ⟨ok,b,eq⟩ := read_iff.mp h
    exact (zero ((PrivateRecord.unique eq).1.symm ▸ ok)).elim

end SoraSwap.PrivateAdmission
