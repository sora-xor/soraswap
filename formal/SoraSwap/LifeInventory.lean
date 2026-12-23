/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.LifeRun

/-! Equality of the two complete key sets at each endpoint, and
extensional equality of the closing token image to ordered replay. -/
namespace SoraSwap.LifeInventory
open StateRoot (Bytes)
open LifeRun (Context Row endState run)
open KeyedImage (Extract found)
open StateJournal (Image)
open QuantityLifecycle (Tables)

def domain (a b : Extract) := a.cells.all fun pair => (b.image pair.1).isSome

def paired (definitions tokens : Extract) := domain definitions tokens && domain tokens definitions

def subset (xs : Extract) (f g : Image) := xs.cells.all fun p => decide (f p.1 = g p.1)

def finish (ctx : Context) (b : Tables) (rows : List Row) :=
  let f := endState ctx b.initial.image rows
  let g := b.final.image
  subset b.initial f g && subset b.final f g && rows.all (fun row => decide (f row.key = g row.key))

variable {a b : Extract} {ctx : Context} {tables : Tables} {rows : List Row} {k v : Bytes}

theorem present (ok : domain a b = true) (seen : a.image k = some v) :
    ∃ w, b.image k = some w := by
  simp only [domain,List.all_eq_true] at ok
  exact Option.isSome_iff_exists.mp (ok (k,v) (found seen))

theorem correspondence (ok : paired a b = true) (k : Bytes) :
    (∃ w, a.image k = some w) ↔ (∃ w, b.image k = some w) := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨fun ⟨_,h⟩ => present l h,fun ⟨_,h⟩ => present r h⟩

theorem reflects {f g : Image} (ok : subset a f g = true) (seen : a.image k = some v) :
    f k = g k := by
  simp only [subset,List.all_eq_true,decide_eq_true_eq] at ok
  exact ok (k,v) (found seen)

theorem closing (steps : run ctx tables.initial.image rows = true)
    (ok : finish ctx tables rows = true) :
    endState ctx tables.initial.image rows = tables.final.image := by
  simp only [finish,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  funext key
  cases actual : endState ctx tables.initial.image rows key with
  | some v =>
    rw [← actual]
    rcases LifeRun.origin steps actual with opening | ⟨l,a,t,r,h,eq,_⟩
    · exact reflects ok.1.1 opening
    · rw [← eq]
      exact ok.2 a (by rw [h]; simp)
  | none =>
    cases post : tables.final.image key with
    | none => rfl
    | some v =>
      have same := reflects ok.1.2 post
      exact actual.symm.trans (same.trans post)

end SoraSwap.LifeInventory
