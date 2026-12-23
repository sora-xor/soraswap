/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.MixedAtom
import SoraSwap.RecordData

/-! Transport a checked list of ABI arguments through the complete ordered list of pointers. -/
namespace SoraSwap.MixedRows

open IdSyntax (Profile)
open AssetValues (Values)
open NoritoChecksum (Bytes)
open NumericRecord (atom atoms)
open MixedAtom (encode Verified)

def assemble (p : Profile) (d : UInt16) (vs : Values) :=
  (atoms vs).mapM (encode p d)

def restore (p : Profile) (d : UInt16) (ts : List Bytes) :=
  ts.mapM (MixedAtom.restore p d)

def Allowed (p : Profile) (d : UInt16) (vs : Values) :=
  ∀ pair ∈ vs, MixedAtom.Allowed p d pair.2

def Parsed (vs : Values) :=
  ∀ pair ∈ vs, AssetValues.parse pair.2.text pair.2.kind = some pair.2

structure Aligned (p : Profile) (d : UInt16) (vs : Values) (ts : List Bytes) : Prop where
  count : ts.length = vs.length
  size : ∀ t ∈ ts, t.length ≤ 336
  read : restore p d ts = some (atoms vs)
  atIndex : ∀ (i : Nat) key v, vs[i]? = some (key,v) →
    ∃ raw, ts[i]? = some raw ∧ Verified p d v raw

variable {p : Profile} {d : UInt16} {vs : Values} {ts : List Bytes}

theorem parsed {args params} (ok : AssetValues.decode args params = some vs) : Parsed vs :=
  fun _ h => ((AssetValues.decoded ok).2 _ h).2

theorem cons {pair : String × AssetValues.Value} :
    assemble p d (pair :: vs) = some ts ↔
      ∃ raw rest, encode p d (atom pair.2) = some raw ∧ assemble p d vs = some rest ∧
        raw :: rest = ts := by
  simp only [assemble,atoms,List.map_cons,List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq]
  grind

theorem exists_iff (ok : Parsed vs) :
    (∃ rows, assemble p d vs = some rows) ↔ Allowed p d vs := by
  induction vs with
  | nil => exact ⟨fun _ _ h => (by cases h),fun _ => ⟨[],rfl⟩⟩
  | cons a vs ih =>
    have first := MixedAtom.admitted (p := p) (d := d) (ok a List.mem_cons_self)
    have tail := ih (fun _ h => ok _ (List.mem_cons_of_mem a h))
    constructor
    · rintro ⟨_,yes⟩ x mem
      obtain ⟨raw,rs,one,more,_⟩ := cons.mp yes
      rcases List.mem_cons.mp mem with rfl | h
      · exact first.mp ⟨_,one⟩
      · exact tail.mp ⟨_,more⟩ x h
    · intro allowed
      obtain ⟨raw,one⟩ := first.mpr (allowed _ List.mem_cons_self)
      obtain ⟨rs,more⟩ := tail.mpr (fun _ h => allowed _ (List.mem_cons_of_mem a h))
      exact ⟨_,cons.mpr ⟨_,_,one,more,rfl⟩⟩

theorem aligned (ok : Parsed vs) (yes : assemble p d vs = some ts) :
    Aligned p d vs ts := by
  induction vs generalizing ts with
  | nil =>
    have eq : some [] = some ts := yes
    cases eq
    exact ⟨rfl,by simp,rfl,by simp⟩
  | cons a vs ih =>
    obtain ⟨raw,rs,first,tail,rfl⟩ := cons.mp yes
    have one := (MixedAtom.exact (ok _ List.mem_cons_self)).mp first
    have more := ih (fun _ h => ok _ (List.mem_cons_of_mem a h)) tail
    refine ⟨by simp only [List.length_cons,more.count],?_,?_,?_⟩
    · intro b mem
      rcases List.mem_cons.mp mem with rfl | h
      · exact one.bound
      · exact more.size _ h
    · have read := more.read
      unfold restore at *
      simp only [List.mapM_cons,one.read,read,Option.bind_eq_bind,Option.bind_some]
      rfl
    · intro i key v entry
      cases i with
      | zero =>
        have eq : a = (key,v) := Option.some.inj entry
        subst a
        exact ⟨raw,rfl,one⟩
      | succ i => exact more.atIndex i key v entry

theorem numeric (p : Profile) (d : UInt16) (ok : RecordData.collect (atoms vs) = some ts) :
    assemble p d vs = some ts := by
  rw [assemble,RecordData.collect_iff.mp ok]
  clear ok
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    simp only [List.map_cons,List.mapM_cons,ih,encode,Option.bind_eq_bind,Option.bind_some]
    rfl

end SoraSwap.MixedRows
