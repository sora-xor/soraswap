/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ManifestFees

/- Offline fee validator comparison. Output one bit per case in the
order used by tests/test_manifest_fees.py. -/
open SoraSwap.ManifestFees

def component (i : Nat) : Charge :=
  ⟨if i % 2 = 0 then .nexus else .pipelineGas,[(i / 2 % 2).toUInt8],i / 4⟩

def chargeLists : List (List Charge) :=
  let cs := (List.range 12).map component
  [[]] ++ cs.map (fun c => [c]) ++ cs.flatMap (fun x => cs.map (fun y => [x,y])) ++
    [[component 4,component 5,component 6]]

def decision (limits components : List Charge) (mask : Nat) : Char :=
  let sponsor := if mask.testBit 0 then some ([9],1) else none
  let gas := if mask.testBit 1 then some 1 else none
  let height := if mask.testBit 2 then 0 else 1
  let account := if mask.testBit 3 then [4] else [3]
  let source := if mask.testBit 4 then Debit.program [9] else .account account
  let revision := if mask.testBit 5 then some 1 else none
  let capacities := if mask.testBit 6 then [[1]] else []
  let q : Quote := ⟨⟨sponsor,gas,limits⟩,height,components,capacities,source,revision⟩
  if validate [3] q then '1' else '0'

def main : IO Unit := do
  for limits in chargeLists do
    let pairs := chargeLists.map fun cs => decision limits cs 0
    let changed := (List.range 127).map fun n => decision limits limits (n + 1)
    IO.println (String.ofList (pairs ++ changed))
