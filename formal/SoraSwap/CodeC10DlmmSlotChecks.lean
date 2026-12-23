/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DlmmSlot
import SoraSwap.StatePrincipals

/-! Synthetic openings for a name-keyed Positions map. The account is
the public fixture used by StatePrincipals. Each proof is checked against
the commitment of the local store from which it was constructed. -/
namespace SoraSwap.CodeC10DlmmSlotChecks
open AssetValues (Value)
open StateRoot (Bytes)
open StatePrincipals (codec custody accountId)
open StatePoint (Store Proof commitment verify)
open StateOpening (prove)
open StateRecord (Shape pack)
open CodeC10DlmmSlot (key load decode)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 512
set_option Elab.async false

def address := "test.pool"
def name := "position"
def path := (key codec address name).getD []

theorem located : key codec address name = some path := by
  have ok : (key codec address name).isSome = true := by decide +kernel
  obtain ⟨q,hit⟩ := Option.isSome_iff_exists.mp ok
  rw [path,hit]
  rfl

theorem empty :
    load codec address name (commitment none) (prove path none) = some none :=
  CodeC10DlmmSlot.accepted.mpr
    ⟨located,StateOpening.complete path none (by decide) rfl rfl,rfl⟩

theorem wrongName :
    load codec address "other" (commitment none) (prove path none) = none := by
  cases h : load codec address "other" (commitment none) (prove path none) with
  | none => rfl
  | some r =>
    have same := CodeC10DlmmSlot.uniqueKey located (CodeC10DlmmSlot.accepted.mp h).1
    exact (by decide : name ≠ "other") same |>.elim

def db (data : Bytes) : Store := some (.entry path data)

def point (data : Bytes) : Proof := prove path (db data)

/-- Even a malformed record can have a valid point proof. -/
theorem opened {data : Bytes} (fits : data.length ≤ 1048576) :
    verify (commitment (db data)) path (point data) = true ∧
    load codec address name (commitment (db data)) (point data) = decode codec (some data) := by
  have found : (point data).answer = .found data := by
    simp [point,prove,db,StateTree.Tree.terminal,StateOpening.answer]
  have valid : verify (commitment (db data)) path (point data) = true := by
    apply StateOpening.complete path (db data)
    · exact (by decide : 1 < 2^64)
    · change (point data).answer.allowed path = true
      rw [found]
      simp [StatePoint.Answer.allowed,fits]
    · change (point data).valid = true
      rw [StatePoint.Proof.valid,found]
      rfl
  refine ⟨valid,?_⟩
  simp only [load,located,bind,Option.bind_some,valid,found]
  rfl

/-- The two debts and two credits have distinct values. Supplying
a different fourth atom leaves every other byte field unchanged. -/
def fields (debt : Bytes) : List Bytes :=
  [IdentifierFrame.envelope accountId,
   NumericFrame.envelope ⟨.integer,5,0⟩,
   NumericFrame.envelope ⟨.quantity,6,0⟩,
   debt,
   NumericFrame.envelope ⟨.decimal,56,28⟩,
   NumericFrame.envelope ⟨.quantity,34,28⟩,
   NumericFrame.envelope ⟨.quantity,78,28⟩]

def good := pack Shape.position.digest (fields (NumericFrame.envelope ⟨.decimal,12,28⟩))
def bad := pack Shape.position.digest (fields (NumericFrame.envelope ⟨.quantity,12,28⟩))

def expected : List Value :=
  [.account custody,.integer 5,.quantity (6 * 10^28),
   .decimal 12,.decimal 56,.quantity 34,.quantity 78]

/-- Factor parsing and type checking out of the seven identical reads. -/
private theorem unpack {data : Bytes} {xs : List Bytes} {a b c e f g : Value} {d : Option Value}
    (small : data.length ≤ 512 * 1024) (parsed : StateRecord.parse .position data = some xs)
    (typed : StateCell.atoms codec .position xs = [some a,some b,some c,d,some e,some f,some g]) :
    decode codec (some data) =
      d.map (fun v => some [a,b,c,v,e,f,g]) := by
  have known : CodeC10DlmmSlot.columns =
      [⟨CodeC10DlmmSlot.position,0,"owner",.account⟩,
       ⟨CodeC10DlmmSlot.position,1,"bin",.integer⟩,
       ⟨CodeC10DlmmSlot.position,2,"shares",.quantity⟩,
       ⟨CodeC10DlmmSlot.position,3,"debt_base",.decimal⟩,
       ⟨CodeC10DlmmSlot.position,4,"debt_quote",.decimal⟩,
       ⟨CodeC10DlmmSlot.position,5,"credit_base",.quantity⟩,
       ⟨CodeC10DlmmSlot.position,6,"credit_quote",.quantity⟩] := rfl
  simp only [decode,known,CodeC10DlmmSlot.values,StateCell.project,CodeC10DlmmSlot.position,
    small,ite_true,parsed,bind,Option.bind_some,typed]
  cases d <;> rfl

private theorem checked (kind : NumericScalar.Kind) (v : Option Value)
    (debt : StateRecord.atom codec.profile codec.network .decimal
      (NumericFrame.envelope ⟨kind,12,28⟩) = v) :
    let xs := fields (NumericFrame.envelope ⟨kind,12,28⟩)
    let data := pack Shape.position.digest xs
    data.length ≤ 1048576 ∧
    decode codec (some data) = v.map (fun d => some
      [.account custody,.integer 5,.quantity (6 * 10^28),d,.decimal 56,.quantity 34,.quantity 78]) := by
  let xs := fields (NumericFrame.envelope ⟨kind,12,28⟩)
  let data := pack Shape.position.digest xs
  have small : data.length ≤ 512 * 1024 := by
    simp [data,xs,fields,StateRecord.pack,StateRecord.wrap,StateRecord.header,StateRecord.stream,
      NoritoChecksum.length,NoritoChecksum.field_size,(Shape.position.digest).property,
      IdentifierFrame.length,NumericFrame.length,NumericFrame.body_size]
    cases kind <;> decide +kernel
  have fits : ∀ x ∈ xs, x.length < 256^4 := by
    simp only [xs,fields,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
      IdentifierFrame.length,NumericFrame.length,NumericFrame.body_size]
    cases kind <;> decide +kernel
  have bound : data.length ≤ 1048576 := Nat.le_trans small (by decide)
  have parsed : StateRecord.parse .position data = some xs :=
    StateRecord.complete rfl fits bound
  refine ⟨bound,unpack small parsed ?_⟩
  simp only [xs,fields,StateCell.atoms,Shape.fields,List.zipWith_cons_cons, List.cons.injEq,
    debt,eq_self,true_and]
  decide +kernel

theorem valid :
    verify (commitment (db good)) path (point good) = true ∧
    load codec address name (commitment (db good)) (point good) = some (some expected) := by
  obtain ⟨fits,read⟩ := checked .decimal (some (.decimal 12)) (by decide +kernel)
  obtain ⟨proof,raw⟩ := opened (data := good) fits
  exact ⟨proof,raw.trans read⟩

theorem ordered (i : Nat) (f : StateCell.Slot) (column : CodeC10DlmmSlot.columns[i]? = some f) :
    ∃ v, expected[i]? = some v ∧ StateCell.project codec f good = some v ∧ v.kind = f.kind := by
  have read : decode codec (some good) = some (some expected) := by
    have fits := (checked .decimal (some (.decimal 12)) (by decide +kernel)).1
    exact (opened (data := good) fits).2.symm.trans valid.2
  rw [decode,Option.map_eq_some_iff] at read
  obtain ⟨xs,fieldsRead,same⟩ := read
  have exactValues : CodeC10DlmmSlot.values codec good CodeC10DlmmSlot.columns = some expected :=
    fieldsRead.trans same
  obtain ⟨v,hit,got⟩ := (CodeC10DlmmSlot.projections exactValues).2 i f column
  obtain ⟨_,_,_,_,_,kind,_⟩ :=
    StateCell.projected (c := codec) (s := f) (payload := some good) (v := v)
      (by simp [StateCell.decode,got])
  exact ⟨v,hit,got,kind⟩

theorem wrongType :
    verify (commitment (db bad)) path (point bad) = true ∧
    load codec address name (commitment (db bad)) (point bad) = none := by
  obtain ⟨fits,read⟩ := checked .quantity none (by decide +kernel)
  obtain ⟨proof,raw⟩ := opened (data := bad) fits
  exact ⟨proof,raw.trans read⟩

theorem zeroLength :
    verify (commitment (db [])) path (point []) = true ∧
    load codec address name (commitment (db [])) (point []) = none := by
  obtain ⟨proof,raw⟩ := opened (data := []) (by decide)
  exact ⟨proof,raw.trans (by decide +kernel)⟩

end SoraSwap.CodeC10DlmmSlotChecks
