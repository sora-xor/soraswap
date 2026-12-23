/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EmissionProgram

/-! Compare independently defined codec bytes with the extracted
writes, including unmodified quantities and both self-transfer legs. -/
namespace SoraSwap.EmissionEffects
open StateRoot (Bytes)
open QuantityFact (Balance Change Fact)
open QuantitySource (Entry Statement)
open EmissionOps (render append bytes number tag small series series_self series_map)
open EmissionInput (Checked)
open ExportList (many optional)

theorem field (v : Bytes) : render (EmissionOps.field v) = ExportCodec.bytes.put v :=
  bytes v

theorem balance (v : Balance Bytes) :
    render (EmissionProgram.balance v) = ExportEffects.balance.put v := by
  simp only [EmissionProgram.balance,append,field,List.append_assoc]
  rfl

theorem change (op : Change Bytes) :
    render (EmissionProgram.change op) = ExportEffects.change.put op := by
  cases op <;>
    simp only [EmissionProgram.change,append,tag,balance,field,List.append_assoc] <;> rfl

theorem effect (x : Fact Bytes) :
    render (EmissionProgram.effect x) = ExportEffects.effect.put x := by
  simp only [EmissionProgram.effect,append,small,field,change,List.append_assoc]
  rw [← List.append_assoc (ExportCodec.bytes.put x.grant.authority)
    (ExportCodec.bytes.put x.grant.context)]
  rfl

theorem statement (s : Option Statement) :
    render (EmissionProgram.statement s) = (optional ExportEffects.statement).put s := by
  cases s with
  | none => exact tag 0
  | some s =>
    simp only [EmissionProgram.statement,append,tag,small,number,field,
      series_self ExportEffects.effect EmissionProgram.effect _ effect,List.append_assoc]
    rfl

theorem entry (x : Entry) :
    render (EmissionProgram.call x) = ExportEffects.entry.put x := by
  simp only [EmissionProgram.call,append,small,field,statement,List.append_assoc]
  rfl

theorem archive (xs : List Checked) :
    render (series xs (fun x => EmissionProgram.call x.call)) =
      (many ExportEffects.entry).put (xs.map Checked.call) :=
  series_map _ _ _ xs (fun x _ => entry x.call)

theorem different {a b : List Checked}
    (ne : a.map Checked.call ≠ b.map Checked.call) :
    render (series a (fun x => EmissionProgram.call x.call)) ≠
      render (series b (fun x => EmissionProgram.call x.call)) := by
  rw [archive,archive,Ne,ExportEffects.entryOnly]
  exact ne

end SoraSwap.EmissionEffects
