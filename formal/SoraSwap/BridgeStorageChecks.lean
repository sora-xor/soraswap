/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeStorageDelta
import SoraSwap.BridgeStorageReads
import SoraSwap.IdentifierSamples
import SoraSwap.StateOpening

/-! Synthetic service windows for a debit of two units from seven.
The guest supplies relative paths. Each opening uses a scoped key. -/
namespace SoraSwap.BridgeStorageChecks
open BridgeStorageWire (Scope Field reserve consumed relative physical envelope points stored returned)
open BridgeStorageTrace (Window)
open BridgeStorageDelta (record marker review operands)
open BridgeStorageReads (request)
open CodeC10ChildCapture (pointer)
open CodeC10ChildRequest (equalBytes)
open CodeC10MemoryPort (ReadPort)
open CodeC10ArgumentHeap (copy)
open NumericScalar (Scalar)
open StateRoot (Bytes)
open StateJournal (opening verified)
open StatePoint (commitment)
open StateOpening (prove)

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 512
set_option Elab.async false

def scope : Scope :=
  ⟨⟨IdentifierSamples.profile,369⟩,"test.bridge","route","paid","xor","xor#universal"⟩

def path (f : Field) := (relative scope f).getD []
def key (f : Field) := physical scope (path f)
def qty (m : Nat) : Scalar := ⟨.quantity,m,0⟩

def port (a b : Bytes) : ReadPort :=
  fun i => some (copy (copy (fun _ => 0) 0x110000 a) 0x120000 b i)

def compareAt (amount : Nat) : Window :=
  ⟨(1782,0x1014d),0x110000,0x120000,1,
    port (NumericFrame.envelope (qty amount)) (NumericFrame.envelope (qty 7)),fun _ => none⟩

def subtractAt (amount result : Nat) : Window :=
  ⟨(1795,0x10144),0x120000,0x110000,0x110000,(compareAt amount).input,
    port (NumericFrame.envelope (qty result)) []⟩

def write (pc : Nat) (f : Field) (value : Bytes) : Window :=
  ⟨(pc,0x51),0x110000,0x120000,0,
    port (envelope (path f)) (PointerEnvelope.wrap 9 value),fun _ => none⟩

def debit := write 1813 reserve (record (qty 5))
def mark := write 1851 consumed marker

def accepts (amount : Nat) (test sub lock flag : Window) :=
  (review scope (7*10^28) (amount*10^28) test sub lock flag).isSome

/-- Bound and prove the two byte copies once for arbitrary frames. -/
theorem first (a b : Bytes) (fits : a.length ≤ 65536) : equalBytes (port a b) 0x110000 a := by
  change 0x110000 ≠ (0 : Nat) ∧ 0x110000 + a.length < 2^64 ∧ _
  refine ⟨by decide,by omega,List.all_eq_true.mpr ?_⟩
  intro i h
  have lt := List.mem_range.mp h
  change (port a b (0x110000+i) == _) = true
  simp [port,copy,show ¬ 0x120000 ≤ 0x110000+i by omega,lt]

theorem second (a b : Bytes) (fits : b.length ≤ 524327) : equalBytes (port a b) 0x120000 b := by
  change 0x120000 ≠ (0 : Nat) ∧ 0x120000 + b.length < 2^64 ∧ _
  refine ⟨by decide,by omega,List.all_eq_true.mpr ?_⟩
  intro i h
  have lt := List.mem_range.mp h
  change (port a b (0x120000+i) == _) = true
  simp [port,copy,lt]

theorem locate (f : Field) (small : (path f).length < 16384) :
    (envelope (path f)).length ≤ 65536 := by
  have bound := CompactField.short (path f)
  simp only [envelope,PointerEnvelope.length,List.length_append,NoritoChecksum.length,
    NoritoChecksum.field_size,List.length_cons,List.length_nil]
  omega

theorem paths :
    relative scope reserve = some (path reserve) ∧ relative scope consumed = some (path consumed) ∧
    (path reserve).length < 16384 ∧ (path consumed).length < 16384 ∧ key reserve ≠ key consumed := by
  decide +kernel

theorem balance :
    operands (compareAt 2) (subtractAt 2 5) (7*10^28) (2*10^28) ∧
    pointer (subtractAt 2 5).output (subtractAt 2 5).result .quantity = some (qty 5) ∧
    (NumericScalar.units (qty 5)).toNat = 7*10^28 - 2*10^28 ∧
    StateCell.decode scope.codec reserve.slot (some (record (qty 5))) =
      some (some (.quantity (NumericScalar.units (qty 5)).toNat)) ∧
    StateCell.decode scope.codec consumed.slot (some marker) = some (some (.integer 1)) := by
  decide +kernel

theorem writes (lock flag : Window) :
    accepts 2 (compareAt 2) (subtractAt 2 5) lock flag = true ↔
    points lock (path reserve) ∧ stored lock (record (qty 5)) ∧
    points flag (path consumed) ∧ stored flag marker := by
  obtain ⟨args,out,amount,qtyValue,used⟩ := balance
  obtain ⟨a,b,_,_,distinct⟩ := paths
  unfold key at distinct
  simp only [accepts,review,guard,args,out,amount,a,b,ite_eq_left distinct,qtyValue,used,ite_true,bind,pure,
    Option.bind_some]
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false (by simp) (by assumption)

theorem posted :
    accepts 2 (compareAt 2) (subtractAt 2 5) debit mark = true := by
  obtain ⟨_,_,small,tiny,_⟩ := paths
  have lock : (record (qty 5)).length ≤ 524288 := by decide +kernel
  have flag : marker.length ≤ 524288 := by decide +kernel
  exact (writes debit mark).mpr
    ⟨⟨small,first _ _ (locate _ small)⟩,⟨lock,second _ _ (by rw [PointerEnvelope.length]; omega)⟩,
      ⟨tiny,first _ _ (locate _ tiny)⟩,⟨flag,second _ _ (by rw [PointerEnvelope.length]; omega)⟩⟩

/-- Supplying the wrong amount, a false guard, reversed subtraction,
an incorrect difference, zero or an overdraft fails the review. -/
theorem amounts :
    accepts 2 (compareAt 3) (subtractAt 2 5) debit mark = false ∧
    accepts 2 {compareAt 2 with result := 0} (subtractAt 2 5) debit mark = false ∧
    accepts 2 (compareAt 2) {subtractAt 2 5 with first := 0x110000,second := 0x120000}
      debit mark = false ∧
    accepts 2 (compareAt 2) (subtractAt 2 4) debit mark = false ∧
    accepts 0 (compareAt 0) (subtractAt 0 7) debit mark = false ∧
    accepts 8 (compareAt 8) (subtractAt 8 0) debit mark = false := by
  decide +kernel

def unset := record ⟨.integer,0,0⟩

theorem rejected :
    accepts 2 (compareAt 2) (subtractAt 2 5) mark debit = false ∧
    accepts 2 (compareAt 2) (subtractAt 2 5) debit (write 1851 reserve marker) = false ∧
    accepts 2 (compareAt 2) (subtractAt 2 5) debit (write 1851 consumed unset) = false ∧
    accepts 2 (compareAt 2) (subtractAt 2 5) (write 1813 reserve (record (qty 6))) mark = false := by
  simp only [Bool.eq_false_iff,ne_eq,writes]
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · exact (by decide +kernel : ¬ points mark (path reserve)) h.1
  · exact (by decide +kernel : ¬ points (write 1851 reserve marker) (path consumed)) h.2.2.1
  · exact (by decide +kernel : ¬ stored (write 1851 consumed unset) marker) h.2.2.2
  · exact (by decide +kernel : ¬ stored (write 1813 reserve (record (qty 6))) (record (qty 5))) h.2.1

def get (pc : Nat) (f : Field) (seen : Option Bytes) : Window :=
  ⟨(pc,0x50),0x110000,0,if seen.isSome then 0x110000 else 0,
    port (envelope (path f)) [],port (PointerEnvelope.wrap 9 (seen.getD [])) []⟩

theorem readAt {i : Nat} {f : Field} (src : BridgeStorageWire.source i = some f)
    (loc : relative scope f = some (path f)) (small : (path f).length < 16384)
    (s : StateJournal.Sparse) (seen : Option Bytes) :
    request scope s (get i f seen) = true ↔
      ∃ raw, s (key f) = some raw ∧ returned (get i f seen) raw := by
  have hit : points (get i f seen) (path f) := ⟨small,first _ _ (locate _ small)⟩
  have site : (get i f seen).site.1 = i := rfl
  simp only [request,site,src,loc,Option.any_some,Option.any_eq_true,decide_eq_true_eq,hit,
    true_and,key]

def vacant := prove (key consumed) none

/-- A null result needs a verified miss. A pointer to a stored zero
cannot stand in for the miss, even if the application defaults to zero. -/
theorem missing :
    verified (commitment none) [vacant] = true ∧
    request scope (opening [vacant]) (get 1710 consumed none) = true ∧
    request scope (opening []) (get 1710 consumed none) = false ∧
    request scope (opening [vacant]) (get 1710 consumed (some unset)) = false := by
  have obs := readAt (i := 1710) (f := consumed) rfl paths.2.1 paths.2.2.2.1
  have opened : opening [vacant] (key consumed) = some none := by simp [opening,vacant,prove]; rfl
  refine ⟨?_,(obs _ _).mpr ⟨none,opened,rfl⟩,?_,?_⟩
  · have atKey : vacant.path = key consumed := rfl
    have yes : StatePoint.verify (commitment none) (key consumed) vacant = true :=
      StateOpening.complete (key consumed) none (by decide) rfl rfl
    simp [verified,atKey,yes]
  · simp [Bool.eq_false_iff,obs,opening]
  · simp only [Bool.eq_false_iff,ne_eq,obs,opened,Option.some.injEq]
    rintro ⟨_,rfl,bad⟩
    exact (by decide : (0x110000 : CodeC10BytePC.Word) ≠ 0) bad

def storedSeven := record (qty 7)
def db : StatePoint.Store := some (.entry (key reserve) storedSeven)
def found := prove (key reserve) db

/-- One leaf opens the seven-unit reserve. Replaying a six-unit read
or returning a null pointer for the same key fails. -/
theorem stale :
    verified (commitment db) [found] = true ∧
    request scope (opening [found]) (get 1216 reserve (some storedSeven)) = true ∧
    request scope (opening [found]) (get 1216 reserve (some (record (qty 6)))) = false ∧
    request scope (opening [found]) (get 1216 reserve none) = false := by
  have obs := readAt (i := 1216) (f := reserve) rfl paths.1 paths.2.2.1
  have fits : storedSeven.length ≤ 524288 := by decide +kernel
  have answer : found.answer = .found storedSeven := by
    simp [found,prove,db,StateTree.Tree.terminal,StateOpening.answer]
  have opened : opening [found] (key reserve) = some (some storedSeven) := by
    have atKey : found.path = key reserve := rfl
    simp [opening,atKey,answer]; rfl
  refine ⟨?_,(obs _ _).mpr ⟨_,opened,fits,first _ _ ?_⟩,?_,?_⟩
  · have yes : StatePoint.verify (commitment db) (key reserve) found = true := by
      apply StateOpening.complete (key reserve) db
      · exact (by decide : 1 < 2^64)
      · change found.answer.allowed (key reserve) = true
        rw [answer]
        exact decide_eq_true (show storedSeven.length ≤ 1048576 by omega)
      · change found.valid = true
        rw [StatePoint.Proof.valid,answer]
        rfl
    have atKey : found.path = key reserve := rfl
    simp [verified,atKey,yes]
  · rw [PointerEnvelope.length]
    decide +kernel
  · simp only [Bool.eq_false_iff,ne_eq,obs,opened,Option.some.injEq]
    rintro ⟨_,rfl,bad⟩
    exact (by decide +kernel : ¬ returned (get 1216 reserve (some (record (qty 6)))) (some storedSeven)) bad
  · simp only [Bool.eq_false_iff,ne_eq,obs,opened,Option.some.injEq]
    rintro ⟨_,rfl,bad⟩
    exact bad.2.1 rfl

end SoraSwap.BridgeStorageChecks
