/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EmissionEffects

/-! Page boundaries are private to the reader. Count all originals
once and emit them in page order. Delivery positions are synthesized
from the complete, ordered delivery list. -/
namespace SoraSwap.EmissionPages
open StateRoot (Bytes)
open KeyedImage (Cell)
open EmissionOps (Code render append number size valid valid_append valid_size)
open EmissionInput (Delivery Pages)
open EmissionEffects (field)
open EmissionBuffer (checkedAdd)
open ExportList (encode many)

/-- The checked accumulation in Writer::cells, starting at zero. -/
def count : Nat → Pages → Option Nat
  | n,[] => some n
  | n,p :: ps => (checkedAdd n p.length).bind fun k => count k ps

theorem counted {start : Nat} (small : start < 2^64) (ps : Pages) :
    count start ps =
      if start + ps.flatten.length < 2^64 then some (start + ps.flatten.length) else none := by
  induction ps generalizing start with
  | nil => simpa [count] using (show start < 2^64 from small)
  | cons p ps ih =>
    simp only [count,checkedAdd,List.flatten_cons,List.length_append,← Nat.add_assoc]
    by_cases room : start + p.length < 2^64
    · rw [ite_eq_left room,Option.bind_some,ih room]
    · rw [ite_eq_right room,Option.bind_none,ite_eq_right (by omega)]

theorem total (ps : Pages) :
    count 0 ps = some ps.flatten.length ↔ ps.flatten.length < 2^64 := by
  rw [counted (by decide : 0 < 2^64),Nat.zero_add]
  split <;> simp_all

theorem cells_fit {ps : Pages} (ok : valid (EmissionProgram.cells ps) = true) :
    count 0 ps = some ps.flatten.length := by
  rw [EmissionProgram.cells,valid_append,valid_size] at ok
  exact (total ps).mpr (by simpa using ok.1)

theorem chunks (ps : Pages) :
    EmissionProgram.cells ps = EmissionOps.series ps.flatten EmissionProgram.cell := by
  have flat : ps.flatten.flatMap EmissionProgram.cell =
      ps.flatMap (fun page => page.flatMap EmissionProgram.cell) := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [ih]
  rw [EmissionProgram.cells,EmissionOps.series,List.length_flatten,flat]

theorem cell (x : Cell) :
    render (EmissionProgram.cell x) = (ExportCodec.pair ExportCodec.bytes ExportCodec.bytes).put x := by
  rw [EmissionProgram.cell,append,field,field]
  rfl

theorem cells (ps : Pages) :
    render (EmissionProgram.cells ps) = ExportFields.cells.put ps.flatten := by
  rw [chunks]
  exact EmissionOps.series_self _ _ _ cell

theorem row (x : Delivery × Nat) :
    render (EmissionProgram.row x) = ExportFields.row.put (EmissionInput.row x.2 x.1) := by
  simp only [EmissionProgram.row,append,number,field,List.append_assoc]
  rfl

theorem rows (ds : List Delivery) :
    render (ds.zipIdx.flatMap EmissionProgram.row) =
      encode ExportFields.row (ds.mapIdx EmissionInput.row) := by
  rw [List.mapIdx_eq_zipIdx_map]
  exact EmissionOps.loop _ _ _ _ fun x _ => row x

theorem deliveries (ds : List Delivery) :
    render (size ds.length ++ size ds.length ++ size ds.length ++
      ds.zipIdx.flatMap EmissionProgram.row) = ExportFields.transactions.put (EmissionInput.capture ds) := by
  simp only [append,number,rows,List.append_assoc]
  simp only [ExportFields.transactions,ExportCodec.adapt,ExportCodec.pair,ExportList.many,
    EmissionInput.capture,List.length_mapIdx]
  rfl

theorem events (xs : List Bytes) :
    render (EmissionOps.series xs EmissionOps.field) = (many ExportCodec.bytes).put xs :=
  EmissionOps.series_self _ _ _ field

end SoraSwap.EmissionPages
