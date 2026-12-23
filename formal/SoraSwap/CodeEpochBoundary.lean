/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochIsolation
import SoraSwap.CodeEpochFields

/-! All Name-indexed maps in the checked auction ABI are covered by the
order isolation test. This separates symbolic order identifiers and
fixes the explicit publication calls on the indicated paths, including
rejections. Host replies to shared inputs must still agree. -/
namespace SoraSwap.CodeEpochBoundary
open CodeEpochMachine (Event Cell Host invoke)
open CodeEpochOrder (Agrees)
open CodeEpochIsolation (Path localEvent orderMap)
open CodeEpochBlocks (load)
open CodeC10Policy (Loaded)
open CodeEpochMove (exposed)

def nameFields := (CodeEpochABI.fields.filter fun f => f.key == some 7).map (·.index)

theorem inventory :
    nameFields = [23,8,9,20,64,60,18,65,66,32,26] ∧ nameFields.all orderMap = true := by
  decide +kernel

theorem outside {other : Cell} (apart : other ≠ .id)
    {f : CodeData.Field} (inABI : f ∈ CodeEpochABI.fields) (name : f.key = some 7) :
    localEvent (.lookup (.key f.index (.encoded 7 other))) = false ∧
    ∀ data, localEvent (.write (.key f.index (.encoded 7 other)) data) = false := by
  have key : f.index ∈ nameFields :=
    List.mem_map.mpr ⟨f,List.mem_filter.mpr ⟨inABI,by simp [name]⟩,rfl⟩
  exact CodeEpochIsolation.foreign _ (List.all_eq_true.mp inventory.2 _ key) _ apart

variable {x : Loaded} {h k : Host}

theorem protectedOrder (ok : CodeEpochImage.Checked x) (p : Path)
    (agrees : Agrees h p.replies p.result) :
    ∃ r, invoke (load x.file) p.frame h = some r ∧ exposed r = p.publications ∧
      (∀ f ∈ CodeEpochABI.fields, f.key = some 7 → ∀ other : Cell, other ≠ .id →
        .lookup (.key f.index (.encoded 7 other)) ∉ r.log ∧
        ∀ data, .write (.key f.index (.encoded 7 other)) data ∉ r.log) ∧
      ∀ other : Host, (∀ v ∈ r.log, localEvent v = true → CodeEpochReplay.query v → h v = other v) →
        invoke (load x.file) p.frame other = some r := by
  have ⟨reads,exposure⟩ := CodeEpochIsolation.footprint p
  refine ⟨p.result,CodeEpochOrder.actual ok (CodeEpochIsolation.kernel p) agrees,exposure,?_,?_⟩
  · intro f mem name other diff
    have ⟨read,write⟩ := outside diff mem name
    exact ⟨fun hit => Bool.false_ne_true (read.symm.trans (List.all_eq_true.mp reads _ hit)),
      fun data hit => Bool.false_ne_true ((write data).symm.trans (List.all_eq_true.mp reads _ hit))⟩
  · intro other same
    exact CodeEpochIsolation.run ok p (fun v mem allowed query =>
      (agrees v mem query).trans (same v mem allowed query))

/-- Changing all lookup replies scoped to a distinct order is an
instance of the preceding result. No assumption on those replies is needed. -/
def replace (other : Cell) (h k : Host) : Host
  | .lookup (.key i (.encoded 7 arg)) =>
    if orderMap i && arg == other then k (.lookup (.key i (.encoded 7 arg)))
    else h (.lookup (.key i (.encoded 7 arg)))
  | v => h v

theorem independent (ok : CodeEpochImage.Checked x) (p : Path)
    (agrees : Agrees h p.replies p.result) (other : Cell) (apart : other ≠ .id) (new : Host) :
    invoke (load x.file) p.frame (replace other h new) =
      invoke (load x.file) p.frame h := by
  obtain ⟨r,ran,_,_,preserves⟩ := protectedOrder ok p agrees
  rw [ran]
  apply preserves
  intro v _ allowed _
  unfold replace
  split
  · split
    · rename_i condition
      simp only [Bool.and_eq_true,beq_iff_eq] at condition
      rw [condition.2] at allowed
      exact False.elim (Bool.false_ne_true
        ((CodeEpochIsolation.foreign _ condition.1 _ apart).1.symm.trans allowed))
    · rfl
  · rfl

end SoraSwap.CodeEpochBoundary
