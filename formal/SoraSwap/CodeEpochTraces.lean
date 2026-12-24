/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochExec
import SoraSwap.CodeEpochCapacity

/-! Symbolic traces of the frames of the close. Each covers one choice of
answers, and the kernel evaluates the decoded words for it. -/
namespace SoraSwap.CodeEpochTraces
open CodeEpochMachine CodeEpochExec
open CodeEpochBlocks (known)
open CodeEpochSizing (one floorMode ceilMode decimalOfQuantity zero)

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem scaleTrace (found explicit : Bool) :
    trace known .assetScale (CodeEpochSizing.scales found explicit) 700 (initial .assetScale) =
      some (if found then (.returned [if explicit then .scale .asset else .lit 12],
          [.publish .asset,.definition .asset,.explicit .asset])
        else (.aborted 3 35,[.publish .asset,.definition .asset,.publish (.lit 3)])) := by
  cases found <;> cases explicit <;> decide +kernel

theorem unitTrace : trace known .unit (fun _ => none) 700 (initial .unit) =
    some (.returned [.div 0x10147 (.lit 13) one .digits ceilMode],[]) := by decide +kernel

theorem priceTrace : trace known .tickPrice (fun _ => none) 700 (initial .tickPrice) =
    some (.returned [.binary 0x10125 (.unary 0x10120 .tick) (.lit 74)],[.publish .tick]) := by
  decide +kernel

theorem lotTrace (smallLot : Bool) :
    trace known .lot (CodeEpochSizing.single CodeEpochSizing.small smallLot) 700 (initial .lot) =
      some (.returned [if smallLot then zero else CodeEpochSizing.size],
        (CodeEpochSizing.lotLog smallLot).log) := by
  cases smallLot <;> decide +kernel

theorem wholeTrace (disabled : Bool) :
    trace known .whole (CodeEpochSizing.single CodeEpochSizing.noLot disabled) 700 (initial .whole) =
      some (.returned [if disabled then .qty else
          .mulDiv 0x10150 CodeEpochSizing.count (decimalOfQuantity .lot) one (.lit 12) floorMode],
        (CodeEpochSizing.wholeLog disabled).log) := by
  cases disabled <;> decide +kernel

theorem amountTrace (found : Bool) : trace known .amount (fun _ => some found) 700 (initial .amount) =
    some (.returned [if found then CodeEpochOrder.stored 64 else .lit 34],
      [.lookup (CodeEpochOrder.key 64)]) := by
  cases found <;> decide +kernel

theorem activeTrace (on : Bool) :
    trace known .active (fun v => match v with | .lookup _ => some true | _ => some on) 700
      (initial .active) =
      some (if on then .returned [.raw 0] else .aborted 3 7,
        [.lookup (.lit 0),.test 14 0x1010a (.field (.lit 0)) (.lit 2)] ++
          if on then [] else [.publish (.lit 3)]) := by
  cases on <;> decide +kernel

theorem distanceTrace (above : Bool) :
    trace known .distance (fun _ => some above) 700 (initial .distance) =
      some (.returned [if above then .binary 0x10144 (.parameter 0) (.parameter 1)
        else .binary 0x10144 (.parameter 1) (.parameter 0)],
        [.test 3736 0x1014f (.parameter 0) (.parameter 1)]) := by
  cases above <;> decide +kernel

theorem nameTrace : trace known .triggerName (fun _ => none) 700 (initial .triggerName) =
    some (.returned [.lit 56],[]) := by decide +kernel

theorem crossTrace (side limit bid ge ask le : Bool) :
    trace known .crosses (CodeEpochCapacity.crossHost side limit bid ge ask le) 700
      (initial .crosses) =
      some (.returned [CodeEpochCapacity.flag (bid && ge) ((bid && ge) || (ask && le))],
        (CodeEpochCapacity.crossLog side limit bid ge ask le).log) := by
  cases side <;> cases limit <;> cases bid <;> cases ge <;> cases ask <;> cases le <;>
    decide +kernel

theorem capacityTrace (bid noAmount badTick : Bool) :
    trace known .capacity (CodeEpochCapacity.capacityHost bid noAmount badTick) 700
      (initial .capacity) =
      some (.returned [if bid then .out 702 else .out 736],
        (CodeEpochCapacity.capacityLog bid noAmount badTick).log) := by
  cases bid <;> cases noAmount <;> cases badTick <;> decide +kernel

end SoraSwap.CodeEpochTraces
