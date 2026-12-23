/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StateCell
import SoraSwap.StateOpening

/-! Recover the whole Positions[name] record from a point opening.
An invalid proof, malformed present value and authenticated absence
have different semantics. -/
namespace SoraSwap.CodeC10DlmmSlot
open AssetValues (Value)
open StatePoint (Proof Store commitment verify)
open StateCell (Codec Slot path project)
open StateRoot (Word Bytes Conflict)
open StateRecord (Shape)

def owner := "dlmm.dlmm_pool"
def position : StateLayout.Field := ⟨"Positions",some .name,.position⟩

def columns : List Slot :=
  Shape.position.fields.zipIdx.map fun (field,i) => ⟨position,i,field.1,field.2⟩

theorem declared :
    position ∈ StateLayout.fields owner ∧ columns.length = 7 ∧
    columns.map Slot.name = ["Positions.owner","Positions.bin","Positions.shares",
      "Positions.debt_base","Positions.debt_quote","Positions.credit_base","Positions.credit_quote"] ∧
    (columns.all fun f => decide (StateCell.select owner f.name (some (.name "")) = some f)) = true := by
  decide +kernel

def key (c : Codec) (addr raw : String) :=
  path c addr "Positions" (some (.name raw))

def values (c : Codec) (data : Bytes) : List Slot → Option (List Value)
  | [] => some []
  | f :: fs => do return (← project c f data) :: (← values c data fs)

def decode (c : Codec) : Option Bytes → Option (Option (List Value))
  | none => some none
  | some data => (values c data columns).map some

def load (c : Codec) (addr raw : String) (root : Word) (p : Proof) := do
  let q ← key c addr raw
  guard (verify root q p)
  decode c p.answer.result

structure Trusted (db : Store) (p : Proof) : Prop where
  fits : StatePoint.size db < 2^64
  separate : ¬ Conflict p.frames (StatePoint.trace db p.path)

variable {c : Codec} {addr raw name : String} {root : Word} {p a : Proof} {db : Store}
  {q data : Bytes} {fs : List Slot} {xs : List Value} {r t : Option (List Value)}

theorem uniqueKey (one : key c addr raw = some q) (two : key c addr name = some q) :
    raw = name := by
  have eq : Value.name raw = Value.name name := StateCell.unique_path rfl one two
  exact Value.name.inj eq

theorem accepted :
    load c addr raw root p = some r ↔
    key c addr raw = some p.path ∧ verify root p.path p = true ∧ decode c p.answer.result = some r := by
  simp only [load,bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨q,hit,_,good,rest⟩
    have ok : verify root q p = true := by simpa [guard] using good
    have eq : p.path = q := by
      simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ok.1.1.1.2.1
    exact eq ▸ ⟨hit,ok,rest⟩
  · rintro ⟨hit,ok,rest⟩
    exact ⟨_,hit,(),by simp [ok,guard],rest⟩

theorem bound (trust : Trusted db p) (ok : load c addr raw (commitment db) p = some r) :
    key c addr raw = some p.path ∧ p.answer.result = StatePoint.read db p.path ∧
    decode c (StatePoint.read db p.path) = some r := by
  obtain ⟨atKey,valid,got⟩ := accepted.mp ok
  have value := StatePoint.sound trust.fits valid trust.separate
  exact ⟨atKey,value,value ▸ got⟩

theorem absent (trust : Trusted db p) (ok : load c addr raw (commitment db) p = some r) :
    r = none ↔ StatePoint.read db p.path = none := by
  have parsed := (bound trust ok).2.2
  cases h : StatePoint.read db p.path <;> simp [h,decode] at parsed ⊢
  · exact parsed.symm
  · obtain ⟨_,_,rfl⟩ := parsed
    simp

theorem consistent (trust : Trusted db p) (other : Trusted db a)
    (one : load c addr raw (commitment db) p = some r)
    (two : load c addr raw (commitment db) a = some t) : r = t := by
  obtain ⟨first,_,h⟩ := bound trust one
  obtain ⟨second,_,g⟩ := bound other two
  rw [Option.some.inj (first.symm.trans second)] at h
  exact Option.some.inj (h.symm.trans g)

theorem projections (ok : values c data fs = some xs) :
    xs.length = fs.length ∧
    ∀ (i : Nat) f, fs[i]? = some f → ∃ v, xs[i]? = some v ∧ project c f data = some v := by
  induction fs generalizing xs with
  | nil =>
    cases ok
    simp
  | cons f fs ih =>
    simp only [values,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨v,head,ys,rest,rfl⟩ := ok
    obtain ⟨len,each⟩ := ih rest
    refine ⟨by simp [len],?_⟩
    intro i g hit
    cases i with
    | zero =>
      cases Option.some.inj hit
      exact ⟨_,rfl,head⟩
    | succ i => exact each i g hit

theorem present (trust : Trusted db p) (ok : load c addr raw (commitment db) p = some (some xs)) :
    xs.length = 7 ∧ ∃ bytes, StatePoint.read db p.path = some bytes ∧
      ∀ (i : Nat) f, columns[i]? = some f → ∃ v fields atom,
        xs[i]? = some v ∧ project c f bytes = some v ∧
        bytes = StateRecord.pack f.field.shape.digest fields ∧
        fields.length = f.field.shape.fields.length ∧ fields[f.index]? = some atom ∧
        v.kind = f.kind ∧ MixedAtom.Verified c.profile c.network v atom := by
  have parsed := (bound trust ok).2.2
  cases h : StatePoint.read db p.path with
  | none => simp [h,decode] at parsed
  | some data =>
    rw [h,decode,Option.map_eq_some_iff] at parsed
    obtain ⟨_,read,same⟩ := parsed
    cases Option.some.inj same
    obtain ⟨len,each⟩ := projections read
    refine ⟨len.trans declared.2.1,data,rfl,?_⟩
    intro i f hit
    obtain ⟨v,idx,val⟩ := each i f hit
    obtain ⟨fields,atom,packed,arity,stored,kind,valid⟩ :=
      StateCell.projected (c := c) (s := f) (payload := some data) (v := v)
        (by simp [StateCell.decode,val])
    exact ⟨v,fields,atom,idx,val,Option.some.inj packed,arity,stored,kind,valid⟩

end SoraSwap.CodeC10DlmmSlot
