/- SPDX-License-Identifier: Apache-2.0 -/
import Iroha.Core.Events

/-!
A common representation of native ledger events, compiled separately
against both pinned Lean toolchains. Separate the principal posting of
each successful handler from its admission, maintenance and other writes.
-/
namespace SoraSwap.NativeEffects

open Iroha (Ledger LedgerEvent AssetKey AssetDefId replay)

structure Segment where
  prior : List LedgerEvent
  operation : LedgerEvent
  later : List LedgerEvent

def Segment.trace (r : Segment) := r.prior ++ r.operation :: r.later

def trace (rows : List Segment) := rows.flatMap Segment.trace

def principal (rows : List Segment) := rows.map Segment.operation

end SoraSwap.NativeEffects
