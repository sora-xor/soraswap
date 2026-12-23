/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EmissionPaths
import SoraSwap.EmissionPages

/-! Reassemble the sequence of writes into the independent codec.
The proof includes every delivery, table, trace and ordered host path. -/
namespace SoraSwap.EmissionLayout
open StateRoot (Bytes)
open EmissionInput (Projection document supported)
open EmissionProgram (program)
open EmissionOps (valid valid_append render append number literal tag)
open ExportRecord (write)
open ExportCodec (bytes)
open ExportList (many encode)
open StatementMessage (uleb)

variable {p : Projection}

set_option maxHeartbeats 1500000

theorem variants (ok : valid (program p) = true) : supported p = true := by
  obtain ⟨head,last⟩ := (valid_append _ _).mp ok
  exact Bool.and_eq_true_iff.mpr
    ⟨EmissionPaths.seeds_safe _ ((valid_append _ _).mp head).2,EmissionPaths.paths_safe _ last⟩

theorem cellCounts (ok : valid (program p) = true) :
    ∀ ps ∈ [p.opening.assets,p.opening.definitions,p.closing.assets,p.closing.definitions,
        p.opening.incarnations,p.closing.incarnations],
      EmissionPages.count 0 ps = some ps.flatten.length := by
  unfold program at ok
  have h₁ := ((valid_append _ _).mp ok).1
  have h₂ := ((valid_append _ _).mp h₁).1
  have h₃ := ((valid_append _ _).mp h₂).1
  have h₄ := ((valid_append _ _).mp h₃).1
  have h₅ := (valid_append _ _).mp h₄
  have h₆ := (valid_append _ _).mp h₅.1
  have h₇ := (valid_append _ _).mp h₆.1
  have h₈ := (valid_append _ _).mp h₇.1
  have h₉ := (valid_append _ _).mp h₈.1
  have h₁₀ := (valid_append _ _).mp h₉.1
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨EmissionPages.cells_fit h₁₀.2,EmissionPages.cells_fit h₉.2,
    EmissionPages.cells_fit h₈.2,EmissionPages.cells_fit h₇.2,EmissionPages.cells_fit h₆.2,
    EmissionPages.cells_fit h₅.2⟩

theorem layout (p : Projection) :
    write (document p) = ExportRecord.tag ++
      ((bytes.put p.pin.network ++ (uleb p.pin.height ++
        (bytes.put p.pin.header.val ++ bytes.put p.pin.schema.val))) ++
        ([1] ++ (bytes.put p.parent.val ++ bytes.put p.result.val))) ++
      (uleb p.deliveries.length ++ (uleb p.deliveries.length ++
        (uleb (p.deliveries.mapIdx EmissionInput.row).length ++
        encode ExportFields.row (p.deliveries.mapIdx EmissionInput.row)))) ++
      (many bytes).put p.events ++
      (ExportFields.cells.put p.opening.assets.flatten ++
        (ExportFields.cells.put p.opening.definitions.flatten ++
        (ExportFields.cells.put p.closing.assets.flatten ++
        (ExportFields.cells.put p.closing.definitions.flatten ++
        (ExportFields.cells.put p.opening.incarnations.flatten ++
        ExportFields.cells.put p.closing.incarnations.flatten))))) ++
      (many ExportEffects.entry).put (p.checked.map EmissionInput.Checked.call) ++
      (bytes.put p.executionHeader.val ++
        (many ExportFields.trace).put (p.entries.map EmissionInput.trace)) ++
      ExportFields.paths.put (p.checked.map EmissionInput.column) := by
  simp only [write,ExportRecord.codec,ExportList.domain,ExportRecord.body,document,
    ExportCodec.adapt,ExportCodec.pair,ExportFields.cut,ExportFields.pin,
    ExportFields.transactions,EmissionInput.capture,ExportFields.tables,EmissionInput.images,
    ExportFields.clock,many,ExportCodec.nat,List.append_assoc]
  rfl

theorem bytes_exact (safe : supported p = true) : render (program p) = write (document p) := by
  obtain ⟨seeds,paths⟩ := Bool.and_eq_true_iff.mp safe
  rw [layout]
  unfold program
  simp only [append]
  simp only [number,literal,tag,EmissionEffects.field,EmissionPages.rows,
    EmissionPages.events,EmissionPages.cells,EmissionEffects.archive,EmissionPaths.clocks _ seeds,
    EmissionPaths.paths _ paths,List.length_mapIdx]
  simp only [List.append_assoc]
  rfl

theorem exact (ok : valid (program p) = true) : render (program p) = write (document p) :=
  bytes_exact (variants ok)

end SoraSwap.EmissionLayout
