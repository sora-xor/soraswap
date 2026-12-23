/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FeeLimits
import SoraSwap.FeeSchedule
import SoraSwap.PinPricing

/-! Console adapter for synthetic vectors. Each line is a request.
Amounts in replies use an exact common scale of 28. -/
open SoraSwap

private def showAmount (n : Option Nat) := n.map toString |>.getD "none"

private def limits : List Nat → Option (List ManifestFees.Charge)
  | [] => some []
  | k :: a :: n :: more => do
    guard (k < 2 && a < 256)
    let kind := if k = 0 then ManifestFees.Kind.nexus else .pipelineGas
    return ⟨kind,[a.toUInt8],n⟩ :: (← limits more)
  | _ => none

private def answer (op : String) (ns : List Nat) : Option String := do
  match op, ns with
  | "compare", [x,u,y,v] =>
      return if FeeDecimal.exceeds ⟨x,u⟩ ⟨y,v⟩ then "1" else "0"
  | "fees", [a,i,b,j,c,k,d,l,bytes,count,direct,controller,rate] =>
      let rates : FeeSchedule.Rates := ⟨⟨a,i⟩,⟨b,j⟩,⟨c,k⟩,⟨d,l⟩⟩
      let m : FeeSchedule.Meter := ⟨bytes,count,direct,controller⟩
      return s!"{showAmount (FeeSchedule.nexus rates m)} {FeeSchedule.pipeline m rate}"
  | "pin", [flag,x,u,bytes,reps,start,stop,period] =>
      guard (flag < 2)
      return showAmount (PinPricing.quote ⟨flag == 1,⟨x,u⟩,bytes,reps,start,stop,period⟩)
  | "limits", ga :: g :: na :: n :: cs =>
      guard (ga < 256 && na < 256)
      let b : FeeLimits.Bill := ⟨[ga.toUInt8],g,[na.toUInt8],n⟩
      return if FeeLimits.allowed (← limits cs) b then "1" else "0"
  | _, _ => none

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let op :: args := line.trimAscii.toString.splitOn " " | throw (IO.userError "missing op")
    let some value := (args.mapM String.toNat?).bind (answer op)
      | throw (IO.userError "invalid vector")
    IO.println value
