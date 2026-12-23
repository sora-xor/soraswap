/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorStorage
import SoraSwap.CodeOperatorFootprint
import SoraSwap.CodeOperatorDefinitions

/-! Interpret all staged writes of successful image invocations in order.
An atomic commit applies the writes only when the ledger accepts. -/
namespace SoraSwap.CodeOperatorWrites
open CodeOperatorSelect (Frame Registry input select)
open CodeOperatorStorage (Store snapshot store after Canonical Fits)
open CodeOperatorDecode (Raw writes changes expected plain deposit release)
open CodeOperatorExecution (Proposal resolve write reading dry)
open CodeOperatorCommit (execute proposal applied)
open CodeOperatorRuntime (preview inspect planned actual)
open OperatorExecution (Service Context State Call Result)
open CodePolicy (Loaded)

variable {n m : Nat} {f : Frame n} {raw : Raw} {p : Proposal n} {x : Loaded}

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem fits (hit : expected (select f) = some raw) :
    Fits f raw.edit ∧ select f ≠ .withdraw .self := by
  refine ⟨?_,fun eq => by rw [eq] at hit; contradiction⟩
  cases act : f.method <;> cases row : f.row <;>
    simp only [select,act,row,CodeOperatorSelect.registration,CodeOperatorSelect.delay,
      CodeOperatorSelect.bond,CodeOperatorSelect.heartbeat,CodeOperatorSelect.withdraw,
      CodeOperatorSelect.request,CodeOperatorSelect.claim,CodeOperatorSelect.accrual] at hit
  all_goals repeat' split at hit
  all_goals cases hit
  all_goals simp [Fits,row] <;> first | omega | contradiction

theorem snapshotExact (ok : CodeOperatorImage.Checked x) (h : Nat)
    (valid : ∀ r, f.row = some r → Canonical r) (seen : preview x.file f = some p) :
    ∃ r, inspect x.file f = some r ∧
      store f h (writes r.log) = some (after f h p.change p.health) := by
  rw [planned ok,dry] at seen
  obtain ⟨z,expectedRaw,proposal⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨guarded,success⟩ := fits expectedRaw
  have tracked := (CodeOperatorFootprint.bounded ok
    (CodeOperatorTrace.image ok (select f))).2.1
  rw [CodeOperatorFootprint.edits,ite_eq_right success,expectedRaw,Option.map_some,Option.getD_some]
    at tracked
  obtain ⟨flow,_,proposal⟩ := Option.bind_eq_some_iff.mp proposal
  obtain ⟨change,written,proposal⟩ := Option.bind_eq_some_iff.mp proposal
  obtain ⟨amount,_,eq⟩ := Option.bind_eq_some_iff.mp proposal
  cases eq
  refine ⟨_,actual ok f,?_⟩
  rw [tracked]
  exact CodeOperatorStorage.evaluated h valid guarded written

end SoraSwap.CodeOperatorWrites
