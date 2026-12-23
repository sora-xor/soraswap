/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ArgumentOutput
import SoraSwap.IdentifierSamples

/-! Exercise the public synthetic DLMM swap fixture with a nearly full
INPUT window and a nonzero old memory image. -/
namespace SoraSwap.CodeC10ArgumentChecks
open NoritoChecksum (Bytes)
open CodeC10ArgumentHeap (Cursor Output fresh reserve copy)
open CodeC10ArgumentStart (install bank memory arguments start results)
open CodeC10ArgumentRecord (restore rows)
open CodeC10ArgumentBytes (slice envelope)
open IdentifierSamples (profile)

set_option maxRecDepth 8192
set_option exponentiation.threshold 512

private def old : CodeC10Region.Memory := fun _ => 0xa5
private def regs : CodeC10ControlStep.Bank := fun _ => 77

-- MixedVectors.swap supplies the fields in reverse schema order.
private def asset := "4Zust3cNxfvUrJRuFjSMmNXho9rF"
private def fields := [("min_out","1"),("amount_in","1"),("input_asset",asset)]
private def params : List AssetABI.Param :=
  [⟨"input_asset",.asset⟩,⟨"amount_in",.quantity⟩,⟨"min_out",.quantity⟩]
private def values : AssetValues.Values :=
  [("input_asset",.asset asset),("amount_in",.quantity (10^28)),("min_out",.quantity (10^28))]
private def idRow := IdentifierFrame.envelope (.asset
  [0,17,34,51,68,85,70,119,136,153,170,187,204,221,238,255])
private def qtyRow := NumericFrame.envelope ⟨.quantity,1,0⟩
private def batch := [idRow,qtyRow,qtyRow]

private theorem typed : AssetValues.decode fields params = some values := by decide +kernel

private theorem verified : MixedRows.Aligned profile 369 values batch := by
  apply MixedRows.aligned (MixedRows.parsed typed)
  decide +kernel

-- 88 aligned bytes remain in INPUT. The 111-byte identifier spills,
-- the first 85-byte quantity fits INPUT, and the second spills again.
private def near : Cursor := ⟨0x1fff18,0x20ffa5⟩
private def placed : Output :=
  ⟨⟨0x1fffe0,0x20fffd⟩,
    copy (copy (copy old 0x1fff18 idRow) 0x20ffa8 qtyRow) 0x1fff88 qtyRow,
    [0x1fff18,0x20ffa8,0x1fff88]⟩

private theorem installed : install near old batch 1 = some placed := by rfl

example :
    arguments (bank placed 1 regs) (memory placed) = some batch ∧
    restore profile 369 params (bank placed 1 regs) (memory placed) = some values := by
  have ok := CodeC10ArgumentStart.envelopes installed verified regs
  refine ⟨ok,?_⟩
  simp only [restore,ok,Option.bind_eq_bind,Option.bind_some,verified.read]
  exact NumericRecord.recover typed

example :
    idRow.length = 111 ∧ qtyRow.length = 85 ∧
    (install fresh old batch 1).map (fun o => (o.words,o.cursor)) =
      some ([0x200000,0x200070,0x2000c8],⟨0x100000,0x20011d⟩) ∧
    restore profile 369 params.reverse (bank placed 1 regs) (memory placed) = none := by
  decide +kernel

-- The final eight bytes of HEAP are reserved for the result. Padding,
-- previous allocations and the result itself retain their old bytes.
example :
    start placed = 0x1fffe0 ∧ results placed = 0x1ffff8 ∧
    slice (memory placed) 0x1fffe0 24 =
      [0x18,0xff,0x1f,0,0,0,0,0,0xa8,0xff,0x20,0,0,0,0,0,0x88,0xff,0x1f,0,0,0,0,0] ∧
    memory placed 0x1fff17 = 0xa5 ∧ memory placed 0x1fff87 = 0xa5 ∧
    memory placed 0x20ffa4 = 0xa5 ∧ memory placed 0x20ffa7 = 0xa5 ∧
    memory placed 0x20fffd = 0xa5 ∧ memory placed 0x1fffff = 0xa5 ∧
    bank placed 1 regs 14 = 77 := by decide +kernel

-- Reject insufficient result space, missing table space, and exhaustion
-- during the second spill even when earlier rows fit.
example :
    (install near old batch 2).isNone ∧
    (install {near with heap := 0x1fff38} old batch 1).isNone ∧
    (install {near with heap := 0x1fff40} old batch 1).isNone ∧
    (install {near with heap := 0x1fff19} old batch 1).isNone ∧
    (install {near with input := 0x210001} old batch 1).isNone := by decide +kernel

example :
    reserve ⟨0x200000,0x20fff1⟩ 8 = some (0x20fff8,⟨0x200000,0x210000⟩) ∧
    reserve ⟨0x200000,0x20fff1⟩ 9 = none ∧
    reserve ⟨0x1ffff8,0x210000⟩ 7 = some (0x1ffff8,⟨0x200000,0x210000⟩) ∧
    reserve ⟨0x1ffff8,0x210000⟩ 9 = none ∧
    reserve fresh 0 = none := by decide +kernel

example :
    (install fresh old (rows none) 1).map (fun o => (start o,o.words.length,results o)) =
      some (0,0,0x100000) ∧
    (install fresh old [] 8192).isSome ∧ (install fresh old [] 8193).isNone ∧
    (install fresh old [] 0).isNone ∧ (install fresh old [[]] 1).isNone := by decide +kernel

-- A missing final digest byte leaves the previous sentinel in its place.
example :
    envelope (copy old 0x200000 (qtyRow.take 84)) 0x200000 = none ∧
    envelope (copy old 0x200000 [0,16,1,0,0,1,42]) 0x200000 = none := by decide +kernel

-- Synthetic codecs with distinguishable outputs test all four branches.
open CodeC10ArgumentOutput (patterns clear)
private def formats : ResponseTokens.Codecs :=
  ⟨fun s => "J" ++ s,fun s => "U" ++ s,fun s => "B" ++ s⟩

private def selected := patterns profile 369 formats values

example :
    selected ["amount_in"] = some [qtyRow,[49],[74,49],[85,49],[66,49]] ∧
    selected ["input_asset","unknown"] = none ∧ selected [] = some [] := by decide +kernel

-- The quoted escape for the digit 1 crosses a read boundary. The raw
-- prefix is harmless until the last digit completes the decoded value.
example :
    let a : Bytes := [34,92,117,48]
    let b : Bytes := [48,51,49,34]
    (selected ["amount_in"]).any (fun ns =>
      clear ns a && clear ns (b.take 2) && !clear ns (a ++ b)) := by decide +kernel

example : clear [qtyRow] (qtyRow.take 84) = true ∧ clear [qtyRow] qtyRow = false := by
  decide +kernel

end SoraSwap.CodeC10ArgumentChecks
