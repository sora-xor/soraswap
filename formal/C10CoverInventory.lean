/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverRoutes
import C10CoverSource

/-! Recheck the source route and amount inventory in the same namespace as
the concrete signed payment, including every entry of the C10 bundle. -/
namespace CoverPayment
open SoraSwap
open AssetBindings (all)
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem allRoutes : AssetPath.Certified bundle table :=
  ⟨rfl, by decide +kernel⟩

theorem allBindings : AssetBinding.Complete table AssetSignatures.all all :=
  AssetBinding.checked (by decide +kernel)

theorem allAmounts : AmountBindingCoverage.Checked table AssetSignatures.all all :=
  AmountBindingCoverage.verified (by decide +kernel)

theorem included : rule ∈ table := List.mem_of_getElem? (i := 62) rfl

def inventory : WriterAmounts.Model 2 := {model with table}

theorem review : WriterAmounts.Review config inventory :=
  reviewed included abiChecked allBindings allAmounts

theorem sourceAudit {allow : Ledger.Admit 2} {s t : Ledger.State 2}
    (ok : Ledger.run allow s [GuestCover.payment.op] = some t) :
    SourceAudit.Reviewed config inventory (fun _ => none) s (steps allow) :=
  audit review ok

theorem predictedBatch :
    SourceAudit.reconstruct (SourceAudit.fromModel config inventory (fun _ => none))
      [(0,accepted.val)] = some [PostedHistory.batch (invoke authorize)] :=
  reconstructPayment review paid

end CoverPayment
