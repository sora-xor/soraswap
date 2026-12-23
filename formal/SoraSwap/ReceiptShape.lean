/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EmissionInput

/-! Necessary conditions on the serialized rows of a complete selection.
The native reader de-duplicates canonical payload bytes, without using
the detached signature. The D7 archive bounds its call count by u32. -/
namespace SoraSwap.ReceiptShape
open KeyedCoverage (Capture Row)
open EmissionInput (Delivery capture)

def payload (r : Row) := r.transaction.payload

def check (c : Capture) :=
  decide (c.rows.length < 2^32 ∧ (c.rows.map payload).Nodup)

theorem projected (ds : List Delivery) :
    check (capture ds) = true ↔ ds.length < 2^32 ∧ (ds.map Delivery.payload).Nodup := by
  have eq : (capture ds).rows.map payload = ds.map Delivery.payload := by
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map,EmissionInput.position]
    cases ds[i]? <;> rfl
  rw [check,eq]
  simp [capture]

theorem unique {c : Capture} (ok : check c = true) {i j : Nat} {x y : Row}
    (first : c.rows[i]? = some x) (last : c.rows[j]? = some y)
    (same : x.transaction.payload = y.transaction.payload) : i = j := by
  have nodup := (of_decide_eq_true ok).2
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp first
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp last
  apply nodup.eq_of_getElem_eq (i := i) (j := j) (by simpa using hi) (by simpa using hj)
  simpa only [List.getElem_map,payload] using same

end SoraSwap.ReceiptShape
