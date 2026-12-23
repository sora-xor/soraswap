/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ExportFields

/-! Canonical private reader document. Full input consumption and
re-encoding exclude extra bytes and nonminimal natural encodings. -/
namespace SoraSwap.ExportRecord
open StateRoot (Bytes)
open ExportCodec (Codec adapt pair bytes)
open ExportList (many)
open ExportFields (Tables Paths)

structure Record where
  cut : KeyedReceipt.Cut
  transactions : KeyedCoverage.Capture
  events : List Bytes
  tables : Tables
  entries : List QuantitySource.Entry
  clock : LifeClock.Capture
  paths : Paths

def tag := StateRoot.domain "soraswap:certified-asset-review:v1"

def body : Codec Record :=
  adapt (pair ExportFields.cut (pair ExportFields.transactions (pair (many bytes)
    (pair ExportFields.tables (pair (many ExportEffects.entry)
      (pair ExportFields.clock ExportFields.paths))))))
    (fun r => (r.cut,r.transactions,r.events,r.tables,r.entries,r.clock,r.paths))
    (fun (a,b,c,d,e,f,g) => ⟨a,b,c,d,e,f,g⟩) (fun _ => rfl)

def codec := ExportList.domain tag body

def write := codec.put

def read (wire : Bytes) := ExportCodec.parse codec wire

theorem exact {wire : Bytes} {x : Record} : read wire = some x ↔ write x = wire :=
  ExportCodec.exact codec x wire

theorem roundtrip (x : Record) : read (write x) = some x :=
  exact.mpr rfl

theorem unique {x y : Record} : write x = write y ↔ x = y :=
  ExportCodec.unique _

theorem noRemainder (x : Record) {extra : Bytes} (ne : extra ≠ []) :
    read (write x ++ extra) = none :=
  ExportList.suffix _ x ne

theorem canonical {a b : Bytes} {x : Record} (left : read a = some x)
    (right : read b = some x) : a = b :=
  (exact.mp left).symm.trans (exact.mp right)

theorem boundaries {x y : Record} {a b : Bytes} (same : write x ++ a = write y ++ b) :
    x = y ∧ a = b :=
  ExportCodec.injective _ same

theorem long (x : Record) : 32 < (write x).length := by
  change 32 < (tag ++ body.put x).length
  rw [List.length_append]
  exact Nat.lt_of_lt_of_le (by decide +kernel : 32 < tag.length) (Nat.le_add_right _ _)

theorem notWallet (x : Record) (ticket : StatementMessage.Claim) :
    write x ≠ StatementMessage.encode ticket := by
  intro eq
  change tag ++ body.put x = _ at eq
  have first := congrArg (List.take 10) eq
  simp only [StatementMessage.encode,List.append_assoc] at first
  rw [List.take_append_of_le_length (by decide +kernel : 10 ≤ tag.length),
    List.take_append_of_le_length (by decide +kernel : 10 ≤ StatementMessage.domain.length)] at first
  exact (by decide +kernel : tag.take 10 ≠ StatementMessage.domain.take 10) first

theorem notRequest (x : Record) (sha : Bytes → Bytes) (r : CanonicalRequest.Request) :
    write x ≠ CanonicalRequest.signed sha r := by
  intro eq
  have head : (write x).head? = some 115 := by
    change (tag ++ body.put x).head? = _
    rw [List.head?_append,show tag.head? = some 115 by decide +kernel]
    rfl
  rw [eq] at head
  exact (by decide : some (105 : UInt8) ≠ some 115) head

theorem notTransaction (x : Record) (payload : Bytes) :
    write x ≠ PayloadHash.signing payload := by
  intro eq
  exact (Nat.ne_of_gt (long x)) ((congrArg List.length eq).trans (PayloadHash.signing_length _))

end SoraSwap.ExportRecord
