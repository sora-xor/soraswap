/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EmissionRecovery
import SoraSwap.ReceiptShape
import SoraSwap.StatementAuthority

/-! A private transfer between a trusted native reader and a verifier.
The verifier chooses the entire certified cut and a dedicated public
key independently. This envelope does not authorize a wallet read. -/
namespace SoraSwap.ExportGate
open StateRoot (Bytes)
open SigningBoundary (Seed)
open ExportRecord (Record write read)
open KeyedReceipt (Cut)

structure Policy where
  key : Seed
  expected : Cut
  budget : Nat

structure Envelope where
  wire : Bytes
  signature : String

def fits (p : Policy) (e : Envelope) :=
  decide (e.wire.length ≤ p.budget ∧ e.signature.utf8ByteSize = 88)

def layout (p : Policy) (r : Record) :=
  decide (ExportFields.cut.put r.cut = ExportFields.cut.put p.expected ∧
    r.cut.global = true ∧ 2 ≤ r.cut.pin.height) &&
  KeyedCoverage.complete r.transactions && QuantitySource.complete r.entries &&
  decide (r.transactions.rows.length = r.entries.length ∧
    r.clock.traces.map LifeClock.Trace.identity = r.entries.map QuantitySource.Entry.identity ∧
    r.paths.length = r.entries.length) && ReceiptShape.check r.transactions && EmissionRecovery.check r

def receive (p : Policy) (e : Envelope) : Option Record :=
  if fits p e && StatementAuthority.key p.key && EdDelivery.verify p.key e.wire e.signature then
    (read e.wire).filter (layout p)
  else none

structure Accepted (p : Policy) (e : Envelope) (r : Record) : Prop where
  limit : e.wire.length ≤ p.budget
  size : e.signature.utf8ByteSize = 88
  enrolled : StatementAuthority.Public p.key
  signed : EdDelivery.Evidence p.key e.wire e.signature
  bytes : write r = e.wire
  selected : r.cut = p.expected
  global : r.cut.global = true
  height : 2 ≤ r.cut.pin.height
  positions : KeyedCoverage.complete r.transactions = true
  archive : QuantitySource.complete r.entries = true
  rows : r.transactions.rows.length = r.entries.length
  clocks : r.clock.traces.map LifeClock.Trace.identity = r.entries.map QuantitySource.Entry.identity
  paths : r.paths.length = r.entries.length
  selection : ReceiptShape.check r.transactions = true
  writable : EmissionRecovery.possible e.wire

variable {p : Policy} {e : Envelope} {r s : Record}

theorem guard_iff (ok : Bool) (x : Option Record) :
    (if ok then x else none) = some r ↔ ok = true ∧ x = some r := by cases ok <;> simp

theorem accepted : receive p e = some r ↔ Accepted p e r := by
  rw [receive,guard_iff]
  simp only [Option.filter_eq_some_iff,Bool.and_eq_true,fits,layout,
    decide_eq_true_eq,StatementAuthority.key_iff,EdDelivery.verify_iff,ExportRecord.exact,
    ExportCodec.unique,EmissionRecovery.exact]
  constructor
  · rintro ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,f,⟨⟨⟨⟨⟨g,h,i⟩,j⟩,k⟩,l,m,n⟩,sel⟩,o⟩
    rw [f] at o
    exact ⟨a,b,c,d,f,g,h,i,j,k,l,m,n,sel,o⟩
  · rintro ⟨a,b,c,d,f,g,h,i,j,k,l,m,n,sel,o⟩
    rw [← f] at o
    exact ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,f,⟨⟨⟨⟨⟨g,h,i⟩,j⟩,k⟩,l,m,n⟩,sel⟩,o⟩

theorem unique (h : Accepted p e r) (k : Accepted p e s) : r = s :=
  ExportRecord.unique.mp (h.bytes.trans k.bytes.symm)

theorem denied : receive p e = none ↔ ∀ x, ¬ Accepted p e x := by
  simp only [← accepted]
  cases receive p e <;> simp

theorem wrongCut (wire : write r = e.wire) (ne : r.cut ≠ p.expected) :
    receive p e = none := by
  apply denied.mpr
  intro s h
  exact ne ((congrArg Record.cut (ExportRecord.unique.mp (wire.trans h.bytes.symm))).trans h.selected)

theorem wrongKey (bad : ¬ StatementAuthority.Public p.key) :
    receive p e = none :=
  denied.mpr fun _ h => bad h.enrolled

theorem wrongSignature (bad : ¬ EdDelivery.Evidence p.key e.wire e.signature) :
    receive p e = none :=
  denied.mpr fun _ h => bad h.signed

theorem malformed (bad : read e.wire = none) : receive p e = none :=
  denied.mpr fun _ h => by rw [ExportRecord.exact.mpr h.bytes] at bad; contradiction

theorem overBudget (big : p.budget < e.wire.length) : receive p e = none :=
  denied.mpr fun _ h => Nat.not_le_of_lt big h.limit

theorem impossible (bad : ¬ EmissionRecovery.possible e.wire) : receive p e = none :=
  denied.mpr fun _ h => bad h.writable

theorem repeated (wire : write r = e.wire) {i j : Nat} {x y : KeyedCoverage.Row}
    (first : r.transactions.rows[i]? = some x) (last : r.transactions.rows[j]? = some y)
    (same : x.transaction.payload = y.transaction.payload) (distinct : i ≠ j) :
    receive p e = none := by
  apply denied.mpr
  intro s h
  obtain rfl := ExportRecord.unique.mp (wire.trans h.bytes.symm)
  exact distinct (ReceiptShape.unique h.selection first last same)

theorem traceCount (h : Accepted p e r) :
    r.clock.traces.length = r.transactions.rows.length := by
  simpa [h.rows] using congrArg List.length h.clocks

end SoraSwap.ExportGate
