/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DlmmLayout

/-! Two fee claims read one physical tuple in a synthetic pool.
A verified missing leaf selects both zero defaults. A missing proof
or a malformed tuple fails the check. -/
namespace SoraSwap.CodeC10CellsChecks
open CodeC10Cells (Query Claim addressOf paths inspect check)
open CodeC10DlmmLayout (owner)
open StatePoint (Store Proof commitment verify)
open StateOpening (prove)
open StateJournal (opening verified)
open StateRoot (Bytes)
open StateCell (Codec decode)
open AssetValues (Value)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 512
set_option Elab.async false

def codec : Codec := ⟨⟨fun _ => false,fun _ => false⟩,369⟩
def address := "test.pool"

def pot : Query :=
  ⟨⟨⟨"BinFeePotBase",some .integer,.pot⟩,0,"0",.quantity⟩,some (.integer 5),some (.quantity 0)⟩

def growth : Query :=
  ⟨⟨⟨"BinFeePotBase",some .integer,.pot⟩,1,"1",.decimal⟩,some (.integer 5),some (.decimal 0)⟩

def claims (a b : Value) : List Claim := [⟨pot,some a⟩,⟨growth,some b⟩]

def path := (addressOf codec address pot).getD []

theorem located :
    addressOf codec address pot = some path ∧ addressOf codec address growth = some path := by
  have somePath : (addressOf codec address pot).isSome = true := by decide +kernel
  obtain ⟨p,h⟩ := Option.isSome_iff_exists.mp somePath
  rw [path,h]
  exact ⟨rfl,h⟩

theorem shared (a b : Value) : paths codec address (claims a b) = [path] := by
  simp [paths,claims,located.1,located.2,StateJournal.needed]

def db (data : Option Bytes) : Store := data.map fun raw => .entry path raw
def point (data : Option Bytes) := prove path (db data)

theorem opened {data : Option Bytes} (fits : ∀ raw ∈ data, raw.length ≤ 1048576) :
    (point data).path = path ∧ (point data).answer.result = data ∧
    verify (commitment (db data)) path (point data) = true := by
  cases data with
  | none =>
    exact ⟨rfl,rfl,StateOpening.complete path none (by decide) rfl rfl⟩
  | some data =>
    have found : (point (some data)).answer = .found data := by
      simp [point,prove,db,StateTree.Tree.terminal,StateOpening.answer]
    refine ⟨rfl,by rw [found]; rfl,?_⟩
    apply StateOpening.complete path (db (some data))
    · exact (by decide : 1 < 2^64)
    · change (point (some data)).answer.allowed path = true
      rw [found]
      exact decide_eq_true (fits data rfl)
    · change (point (some data)).valid = true
      rw [StatePoint.Proof.valid,found]
      rfl

theorem run {data : Option Bytes} (fits : ∀ raw ∈ data, raw.length ≤ 1048576) (a b : Value) :
    check codec owner address (commitment (db data)) (claims a b) [point data] = true ↔
    (decode codec pot.slot data).map (fun v => v.or pot.fallback) = some (some a) ∧
    (decode codec growth.slot data).map (fun v => v.or growth.fallback) = some (some b) := by
  obtain ⟨whereAt,answer,proof⟩ := opened fits
  have hit : opening [point data] path = some data := by
    simp [opening,whereAt,answer]
  have evaluated (q : Query) (slot : StateCell.select owner q.slot.name q.key = some q.slot)
      (fallback : q.fallback.all (fun v => decide (v.kind = q.slot.kind)) = true)
      (loc : addressOf codec address q = some path) :
      inspect codec owner address (opening [point data]) q =
        (decode codec q.slot data).map fun v => v.or q.fallback := by
    simp only [inspect,slot,fallback,guard,ite_true,loc,bind,pure,Option.bind_some,hit]
    cases decode codec q.slot data <;> rfl
  have cash := evaluated pot (by decide +kernel) rfl located.1
  have rate := evaluated growth (by decide +kernel) rfl located.2
  rw [check,shared]
  simp [claims,whereAt,verified,proof,cash,rate]

def qty := NumericFrame.envelope ⟨.quantity,17,0⟩
def rate := NumericFrame.envelope ⟨.decimal,2,0⟩
def good := StateRecord.pack StateRecord.Shape.pot.digest [qty,rate]
def bad := StateRecord.pack StateRecord.Shape.pot.digest [qty,qty]
def pair := claims (.quantity (17 * 10^28)) (.decimal (2 * 10^28))
def zeros := claims (.quantity 0) (.decimal 0)

theorem fits :
    (∀ raw ∈ some good, raw.length ≤ 1048576) ∧ (∀ raw ∈ some bad, raw.length ≤ 1048576) := by
  simp [good,bad,qty,rate,StateRecord.pack,StateRecord.wrap,StateRecord.header,StateRecord.stream,
    NoritoChecksum.length,NoritoChecksum.field_size,StateRecord.Shape.pot.digest.property,
    NumericFrame.length,NumericFrame.body_size]
  decide +kernel

theorem projections :
    decode codec pot.slot (some good) = some (some (.quantity (17 * 10^28))) ∧
    decode codec growth.slot (some good) = some (some (.decimal (2 * 10^28))) ∧
    decode codec pot.slot (some bad) = none :=
  ⟨StateCell.pot_projection.1,by decide +kernel,StateCell.pot_projection.2.2.2⟩

theorem populated :
    paths codec address pair = [path] ∧
    verify (commitment (db (some good))) path (point (some good)) = true ∧
    check codec owner address (commitment (db (some good))) pair [point (some good)] = true := by
  refine ⟨shared _ _,(opened fits.1).2.2,?_⟩
  rw [pair,run fits.1,projections.1,projections.2.1]
  exact ⟨rfl,rfl⟩

theorem wrongValue (a b : Value) :
    check codec owner address (commitment (db (some good))) (claims a b)
      [point (some good)] = true ↔
    a = .quantity (17 * 10^28) ∧ b = .decimal (2 * 10^28) := by
  rw [run fits.1,projections.1,projections.2.1]
  simp [eq_comm]

/-- The second field's amount tag invalidates even the first projection.
Authenticated type errors cannot be replaced by the zero defaults. -/
theorem wrongType (a b : Value) :
    verify (commitment (db (some bad))) path (point (some bad)) = true ∧
    check codec owner address (commitment (db (some bad))) (claims a b)
      [point (some bad)] = false := by
  refine ⟨(opened fits.2).2.2,Bool.eq_false_iff.mpr ?_⟩
  intro h
  rw [run fits.2,projections.2.2] at h
  simp at h

theorem mismatch :
    let root := commitment (db (some good))
    let evidence := [point (some good)]
    check codec owner address root (claims (.quantity (17 * 10^28 + 1))
      (.decimal (2 * 10^28))) evidence = false ∧
    check codec owner address root (claims (.quantity (17 * 10^28))
      (.quantity (2 * 10^28))) evidence = false := by
  simp only [Bool.eq_false_iff,ne_eq,wrongValue]
  decide +kernel

theorem arity (root : StateRoot.Word) (a b : Value) (p : Proof) :
    check codec owner address root (claims a b) [] = false ∧
    check codec owner address root (claims a b) [p,p] = false := by
  simp [check,shared]

theorem empty :
    verify (commitment none) path (point none) = true ∧
    check codec owner address (commitment none) zeros [point none] = true ∧
    check codec owner address (commitment none) zeros [] = false ∧
    check codec owner address (commitment none) pair [point none] = false := by
  have absent : ∀ raw ∈ (none : Option Bytes), raw.length ≤ 1048576 := by simp
  refine ⟨(opened absent).2.2,(run absent _ _).mpr ⟨rfl,rfl⟩,
    (arity _ _ _ (point none)).1,Bool.eq_false_iff.mpr ?_⟩
  intro ok
  have wrong := ((run absent _ _).mp ok).1
  exact (by decide : some (some (Value.quantity 0)) ≠ some (some (.quantity (17 * 10^28)))) wrong

end SoraSwap.CodeC10CellsChecks
