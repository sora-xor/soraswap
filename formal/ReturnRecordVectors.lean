/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ReturnDispatch
import SoraSwap.ArgumentHash

/-! Differential serialization fixtures. Repeated return bytes and
synthetic numeric arguments test framing and cost without VM execution. -/
open SoraSwap
open CodeC10DeliverySchema (Kind plan)
open CodeC10ReturnRecord (limit lower size schemaSize)
open CodeC10ReturnFrame (digest schema record)
open CodeC10ReturnGas (assess calculated maximum quote)
open CodeC10ReturnDispatch (argumentSchema argumentQuote)
open CodeC10ChildSchema (Spec trade quoteInput poolQuote)
open ArgumentHash (hex)

private def shapes := [
  ("account","dlmm.dlmm_pool.execution_account"),
  ("quantity","dlmm.dlmm_pool.quote_exact_in"),
  ("router","dlmm.dlmm_router.router_config"),
  ("executor","launchpad.liquidity_executor.executor_config")]

-- Straddle the compact lengths for the vector, atom and inner bytes,
-- then both the exact record cap and the pre-copy lower-bound cap.
private def samples (n : Nat) :=
  let tail := List.replicate (n-1) 89
  -- At these sizes increasing the first pointer by one increases the
  -- entire record by one. Subtract the measured overhead from the cap.
  let exact := limit - (size (limit::tail) - limit)
  let neighbors := fun i : Nat => [i-1,i,i+1]
  [39,89,96,97,98,99] ++
    [106,115,120,16360 - CodeC10ReturnRecord.tape tail,16370,16376,
      exact,limit - lower (0::tail)].flatMap neighbors

private def emit (label : String) (ks : List Kind) : IO Unit := do
  let n := ks.length
  let s := schemaSize ks
  let hash := digest ks
  IO.println s!"schema {label} {n} {s} {hex hash} {hex (schema ks)}"
  for len in samples n do
    let ns := len :: List.replicate (n-1) 89
    let bill := calculated s ns
    let fits := decide (size ns ≤ limit)
    let quoted := if lower ns ≤ limit then some bill.read else none
    let accepted := if fits then some bill else none
    unless quote s bill.read ns == quoted && (quote s (bill.read-1) ns).isNone &&
        assess s bill.total ns == accepted && (assess s (bill.total-1) ns).isNone &&
        assess s maximum ns == accepted do
      throw (IO.userError s!"Unexpected gas or admission result for {label} at {len}")
    let bytes := if len < 128 then
      let xs := List.replicate len 7 :: List.replicate (n-1) (List.replicate 89 8)
      hex (record ks xs)
    else "-"
    IO.println s!"record {label} {len} {size ns} {lower ns} {bill.read} {bill.publish} {fits} {bytes}"

set_option exponentiation.threshold 512 in
private def emitArguments (label : String) (s : Spec) : IO Unit := do
  let frame := argumentSchema s
  let hash := PayloadHash.signing (EntrySchema.domain ++ frame)
  IO.println s!"arguments {label} {s.width} {s.pointers.length} {frame.length} {hex hash} {hex frame}"
  -- Vary amount_in from zero to a 64-byte mantissa. Charge the full
  -- envelopes for input_is_base = 1 and min_out = 7 where present.
  for m in ([0,7,128,2^335,2^343,2^510] : List Int) do
    let ns := s.pointers.map fun (key,kind) =>
      let value := if key = "amount_in" then m else if key = "min_out" then 7 else 1
      (NumericFrame.envelope ⟨kind,value,0⟩).length
    IO.println s!"quote {label} {ns.headD 0} {ns.sum} {argumentQuote s ns}"

def main : IO Unit := do
  IO.println s!"limit {limit}"
  for (label,method) in shapes do
    let some ks := plan method | throw (IO.userError s!"Missing return schema for {method}")
    emit label ks
  for (label,s) in [("trade",trade),("quoteInput",quoteInput),("poolQuote",poolQuote)] do
    emitArguments label s
