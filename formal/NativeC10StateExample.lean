/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10StateSchema

namespace SoraSwap.NativeC10StateExample
open NativeC10StateSchema
open NoritoChecksum (Bytes little)
open NativeC10Compact (vector pack fields)
open ClientEcho (utf8)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def leaf (n : UInt8) := box [n]

def mapType (k v : Bytes) := box (16 :: fields [k,v])

def tupleType := box (14 :: vector [leaf 2,leaf 1])

def component (name : String) (ty : Bytes) := box (pack (utf8 name) ++ ty)

def positionType := box (15 :: (pack (utf8 "DlmmPool::Position") ++ vector [
  component "owner" (leaf 7),component "bin" (leaf 0),component "shares" (leaf 2),
  component "debt_base" (leaf 1),component "debt_quote" (leaf 1),
  component "credit_base" (leaf 2),component "credit_quote" (leaf 2)]))

def src (name : String) (ty : Bytes) := fields [pack (utf8 name),ty]

def dst (name text : String) := src name (pack (utf8 text))

theorem orderedCases : project (vector [src "X" (leaf 8),src "Y" (leaf 5),
    src "BinFeePotBase" (mapType (leaf 0) tupleType),
    src "Positions" (mapType (leaf 12) positionType)]) =
    some (vector [dst "X" "AssetDefinitionId",dst "Y" "bytes",
      dst "BinFeePotBase" "StateMap<int, (quantity, decimal)>",
      dst "Positions" ("StateMap<Name, DlmmPool::Position{owner: AccountId, bin: int, " ++
        "shares: quantity, debt_base: decimal, debt_quote: decimal, " ++
        "credit_base: quantity, credit_quote: quantity}>")]) := by
  decide +kernel

theorem empty : project (vector []) = some (vector []) ∧
    project [] = none ∧ project (vector [] ++ [0]) = none := by
  decide +kernel

theorem rejectLengths : project (vector [src "A" (little 8 2 ++ [0])]) = none ∧
    project (vector [src "A" (box [0,0])]) = none ∧
    project (vector [fields [[0x81,0,65],leaf 1]]) = none ∧
    project (vector [fields [pack [255],leaf 1]]) = none := by
  decide +kernel

theorem rejectNested : project (vector [src "A" (leaf 0),
    src "B" (mapType (leaf 12) (leaf 17)),src "C" (leaf 8)]) = none ∧
    label 1 (mapType (leaf 0) (leaf 1)) = none ∧
    label 2 (mapType (leaf 0) (leaf 1)) = some "StateMap<int, decimal>" := by
  decide +kernel

end SoraSwap.NativeC10StateExample
