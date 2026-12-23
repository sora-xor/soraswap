/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EmissionRecovery
import SoraSwap.ExportSample

/-! Exercise the extracted writer on the synthetic native input. These
are placeholder transactions and table cells, never authenticated data. -/
namespace SoraSwap.EmissionExample
open EmissionInput (Projection aligned supported document)
open EmissionWriter (emit)
open ExportSample (sample cut entries events word wire key effects)
open EmissionProgram (program)
open EmissionOps (valid)
open EmissionIdentity (grant)

set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

def first : QuantitySource.Entry :=
  ⟨0,(word 11).val,⟨[16],[17]⟩,none⟩

def second (slot : Nat) : QuantitySource.Entry :=
  ⟨1,(word 13).val,⟨[18],[19]⟩,some ⟨0,⟨slot,[21],[22]⟩,[23],effects⟩⟩

def route := grant ExportSample.route

def message (slot : Nat) : Projection :=
  ⟨cut.pin,cut.parent,cut.result,[⟨[10,11],[12]⟩,⟨[13],[14,15]⟩],events,
    ⟨[[([1],[101])],[([2],[102])]],[[([3],[103])]],[[([6],[106])]]⟩,
    ⟨[[([4],[104])]],[[([5],[105])]],[[([7],[107])]]⟩,
    word 9,[⟨word 11,[⟨0,.pending⟩,⟨1,.registration 0 key⟩]⟩,⟨word 13,[]⟩],
    [⟨first,[[grant (ExportSample.top "register" ExportSample.permission)]]⟩,
     ⟨second slot,[[route,grant (ExportSample.child "issue")],[route],
       [route,grant (ExportSample.child "burn")]]⟩]⟩

def input := message 16384

theorem projection : document input = sample := by rfl

theorem written : emit input 2150 (fun _ _ => true) = some wire := by
  apply (EmissionWriter.exact (by decide : 2150 < 2^64) (fun _ _ _ => rfl)).mpr
  rw [projection,ExportSample.rust]
  exact ⟨by decide +kernel,by decide +kernel,rfl,by decide +kernel⟩

theorem representable : EmissionRecovery.possible wire :=
  ⟨input,2150,_,written⟩

theorem shortage (reserve : EmissionWriter.Reserve) : emit input 2149 reserve = none := by
  apply EmissionWriter.budgetExceeded
  rw [projection,ExportSample.rust]
  decide +kernel

theorem failedAllocation : emit input 2150 (fun _ _ => false) = none := by
  apply EmissionWriter.rejected.mpr
  right
  right
  intro sp
  have first := sp [] EmissionProgram.domain _ (by rfl)
  exact Bool.false_ne_true first.2.2

theorem overflow : valid (program (message (2^64))) = false := by decide +kernel

theorem noSubstitute : ¬ EmissionRecovery.possible (ExportRecord.write (document (message (2^64)))) := by
  rintro ⟨other,limit,reserve,ok⟩
  have pass := (EmissionWriter.transport ok).1
  have equal := EmissionWriter.acceptedRecord ok |>.mp (ExportRecord.roundtrip _)
  have h := (EmissionIdentity.unique (by decide +kernel : supported (message (2^64)) = true)
    (EmissionIdentity.success.mp pass).2.1).mp equal
  rw [← EmissionWriter.repaginated h] at ok
  have bad := (EmissionWriter.success.mp ok).2.1
  rw [overflow] at bad
  contradiction

theorem unsupported :
    valid (EmissionProgram.consumer .unsupported) = false ∧
    valid (EmissionProgram.authorization .runtimeLifecycle) = false ∧
    valid (EmissionOps.index (2^32)) = false ∧
    valid (EmissionOps.size (2^64 - 1)) = true := by decide +kernel

end SoraSwap.EmissionExample
