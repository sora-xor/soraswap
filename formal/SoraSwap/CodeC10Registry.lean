/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Selectors
import SoraSwap.CodeDigest

/-!
Use the complete artifact digest as the lookup key for *every* loaded
file. Check uniqueness on the finite bundle. A registry observation must
match the selected image byte for byte, even when its digest matches.
-/
namespace SoraSwap.CodeC10Registry
open CodeC10Policy (Loaded)
open CodeC10Selectors (Table project Aligned)
open NoritoChecksum (read little)

def digest (x : Loaded) := CodeDigest.hash x.file

structure Verified (files : List Loaded) (codes : List Nat) : Prop where
  computed : files.map digest = codes
  distinct : codes.Nodup

def resolve : List Loaded → List Nat → Nat → Option Loaded
  | x :: xs,h :: hs,k => if h = k then some x else resolve xs hs k
  | _,_,_ => none

variable {files : List Loaded} {codes : List Nat} {x y : Loaded} {k : Nat}

theorem unique (ok : Verified files codes)
    (left : x ∈ files) (right : y ∈ files) (same : digest x = digest y) : x = y := by
  have once := ok.distinct
  rw [← ok.computed] at once
  clear ok
  induction files with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.map_cons,List.nodup_cons] at once
    rcases List.mem_cons.mp left with rfl | l <;>
      rcases List.mem_cons.mp right with rfl | r
    · rfl
    · exact (once.1 (List.mem_map.mpr ⟨_,r,same.symm⟩)).elim
    · exact (once.1 (List.mem_map.mpr ⟨_,l,same⟩)).elim
    · exact ih l r once.2

theorem select (ok : Verified files codes) :
    resolve files codes k = some x ↔ x ∈ files ∧ digest x = k := by
  rw [← ok.computed]
  have once := ok.distinct
  rw [← ok.computed] at once
  clear ok
  induction files with
  | nil => simp [resolve]
  | cons a xs ih =>
    rw [List.map_cons,List.nodup_cons] at once
    simp only [List.map_cons,resolve,List.mem_cons]
    split
    · rename_i h
      constructor
      · rintro e
        cases Option.some.inj e
        exact ⟨.inl rfl,h⟩
      · rintro ⟨rfl|m,eq⟩
        · rfl
        · exact (once.1 (List.mem_map.mpr ⟨x,m,eq.trans h.symm⟩)).elim
    · rename_i h
      constructor
      · intro found
        obtain ⟨m,eq⟩ := (ih once.2).mp found
        exact ⟨.inr m,eq⟩
      · rintro ⟨rfl|m,eq⟩
        · exact (h eq).elim
        · exact (ih once.2).mpr ⟨m,eq⟩

/-- Little-endian image bytes, with the exact length even at zero padding. -/
structure Image where
  size : Nat
  raw : Nat
  deriving DecidableEq

def image (x : Loaded) : Image := ⟨x.file.size,x.file.raw⟩
def Image.bytes (b : Image) := little b.size b.raw

def matchesImage (files : List Loaded) (codes : List Nat) (k : Nat)
    (b : Image) (t : Table) : Option String := do
  let f ← resolve files codes k
  guard (image f = b ∧ project f = some t)
  return f.file.owner

variable {b : Image} {t : Table} {owner : String}

theorem exact (ok : Verified files codes) :
    matchesImage files codes k b t = some owner ↔
      ∃ f ∈ files, digest f = k ∧ image f = b ∧ project f = some t ∧
        f.file.owner = owner := by
  simp only [matchesImage,Option.bind_eq_bind,Option.bind_eq_some_iff,select ok,
    guard,Option.pure_def]
  constructor
  · rintro ⟨f,⟨mem,id⟩,e⟩
    split at e
    · rename_i h
      obtain ⟨_,_,eq⟩ := e
      exact ⟨f,mem,id,h.1,h.2,Option.some.inj eq⟩
    · simp at e
  · rintro ⟨f,mem,id,eq,fields,rfl⟩
    exact ⟨f,⟨mem,id⟩,by simp [eq,fields]⟩

theorem bytes (ok : Verified files codes) (hit : matchesImage files codes k b t = some owner) :
    k = read (CallArtifact.code b.bytes) ∧
    ∃ f ∈ files, f.file.owner = owner ∧ Aligned f t ∧ image f = b ∧
      ∀ g ∈ files, digest g = k → g = f := by
  obtain ⟨f,mem,id,rfl,fields,name⟩ := (exact ok).mp hit
  exact ⟨id.symm.trans (CodeDigest.exact f.file),f,mem,name,CodeC10Selectors.aligned fields,
    rfl,fun _ m eq => unique ok m mem (eq.trans id.symm)⟩

end SoraSwap.CodeC10Registry
