/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StateCell
import SoraSwap.StateOpening

/-! Authenticate typed cells at one root. Selectors that share the
same physical record use a single opening. The outer option in Sparse
distinguishes a missing proof from an actual absent leaf. -/
namespace SoraSwap.CodeC10Cells
open AssetValues (Value)
open StateRoot (Word Bytes)
open StateCell (Slot Codec)
open StatePoint (Store Proof commitment read)
open StateJournal (Sparse verified ConflictAt opening)

structure Query where
  slot : Slot
  key : Option Value
  fallback : Option Value

structure Claim where
  query : Query
  expected : Option Value

def addressOf (c : Codec) (addr : String) (q : Query) :=
  StateCell.path c addr q.slot.field.name q.key

def declared (owner : String) (q : Query) :=
  StateCell.select owner q.slot.name q.key = some q.slot ∧
    ∀ v ∈ q.fallback, v.kind = q.slot.kind

def inspect (c : Codec) (owner addr : String) (s : Sparse) (q : Query) := do
  guard (StateCell.select owner q.slot.name q.key = some q.slot)
  guard (q.fallback.all fun (v : Value) => decide (v.kind = q.slot.kind))
  let path ← addressOf c addr q
  let record ← s path
  let v ← StateCell.decode c q.slot record
  return v.or q.fallback

def paths (c : Codec) (addr : String) (claims : List Claim) :=
  StateJournal.needed ((claims.filterMap fun h => addressOf c addr h.query).map
    (fun path => StateJournal.Event.get path none))

def check (c : Codec) (owner addr : String) (root : Word) (claims : List Claim)
    (ps : List Proof) :=
  decide (ps.map Proof.path = paths c addr claims) && verified root ps &&
    claims.all fun h => decide (inspect c owner addr (opening ps) h.query = some h.expected)

structure Trust (db : Store) (ps : List Proof) : Prop where
  fits : StatePoint.size db < 2^64
  safe : ¬ ConflictAt db ps

def actual (db : Store) : Sparse := fun path => some (read db path)

def Holds (c : Codec) (owner addr : String) (db : Store) (h : Claim) :=
  inspect c owner addr (actual db) h.query = some h.expected

def All (c : Codec) (owner addr : String) (db : Store) (claims : List Claim) :=
  ∀ h ∈ claims, Holds c owner addr db h

variable {c : Codec} {owner addr : String} {q : Query} {v u : Option Value}
  {s t : Sparse} {db : Store} {ps : List Proof} {claims other : List Claim} {h : Claim}

theorem inspected :
    inspect c owner addr s q = some v ↔
    declared owner q ∧ ∃ path data result, addressOf c addr q = some path ∧
      s path = some data ∧ StateCell.decode c q.slot data = some result ∧ result.or q.fallback = v := by
  simp only [inspect,declared,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,guard]
  cases q.fallback <;> simp [and_assoc]

theorem append :
    All c owner addr db (claims ++ other) ↔ All c owner addr db claims ∧ All c owner addr db other := by
  simp only [All,List.mem_append]
  exact ⟨fun run => ⟨fun h mem => run h (.inl mem),fun h mem => run h (.inr mem)⟩,
    fun ⟨l,r⟩ h mem => mem.elim (l h) (r h)⟩

theorem bound (trust : Trust db ps) (ok : check c owner addr (commitment db) claims ps = true) :
    ps.map Proof.path = paths c addr claims ∧ (ps.map Proof.path).Nodup ∧
    All c owner addr db claims := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨eq,verifiedRoot⟩,fields⟩ := ok
  refine ⟨eq,by rw [eq]; exact StateJournal.unique _,?_⟩
  intro field mem
  obtain ⟨allowed,path,data,result,loc,found,readBack,eq⟩ := inspected.mp (fields field mem)
  have real := StateJournal.opened trust.fits verifiedRoot trust.safe path data found
  exact inspected.mpr ⟨allowed,path,data,result,loc,congrArg some real,readBack,eq⟩

theorem unique (a : Holds c owner addr db ⟨q,u⟩)
    (b : Holds c owner addr db ⟨q,v⟩) : u = v :=
  Option.some.inj (a.symm.trans b)

theorem evidence (ok : Holds c owner addr db h) :
    let f := h.query.slot
    let key := h.query.key
    f.field ∈ StateLayout.fields owner ∧ f.field.key = key.map Value.kind ∧
    ∃ path, addressOf c addr h.query = some path ∧
      ((read db path = none ∧ h.expected = h.query.fallback) ∨
       ∃ v fields atom, h.expected = some v ∧
         read db path = some (StateRecord.pack f.field.shape.digest fields) ∧
         fields.length = f.field.shape.fields.length ∧ fields[f.index]? = some atom ∧
         v.kind = f.kind ∧ MixedAtom.Verified c.profile c.network v atom) := by
  obtain ⟨⟨selected,_⟩,path,data,result,whereAt,hit,decoded,same⟩ := inspected.mp ok
  obtain ⟨mem,_,kind,_⟩ := StateCell.declared selected
  have stored := Option.some.inj hit
  refine ⟨mem,kind,path,whereAt,?_⟩
  cases result with
  | none => exact .inl ⟨stored.trans (StateCell.missing.mp decoded),same.symm⟩
  | some v =>
    obtain ⟨fields,atom,record,size,atSlot,sort,typed⟩ := StateCell.projected decoded
    exact .inr ⟨v,fields,atom,same.symm,stored.trans record,size,atSlot,sort,typed⟩

theorem missing {path : Bytes} (loc : addressOf c addr q = some path) (no : s path = none) :
    inspect c owner addr s q = none := by
  cases eq : inspect c owner addr s q with
  | none => rfl
  | some v =>
    obtain ⟨_,_,_,_,found,hit,_⟩ := inspected.mp eq
    cases Option.some.inj (loc.symm.trans found)
    rw [no] at hit
    contradiction

private theorem member (xs : List Bytes) {path : Bytes} (seen : path ∈ xs) :
    path ∈ StateJournal.needed (xs.map fun k => StateJournal.Event.get k none) := by
  induction xs with
  | nil => contradiction
  | cons k xs ih =>
    simp only [List.map_cons,StateJournal.needed,List.mem_cons,List.mem_filter,decide_eq_true_eq]
    by_cases eq : path = k
    · exact .inl eq
    · exact .inr ⟨ih ((List.mem_cons.mp seen).resolve_left eq),eq⟩

theorem covered {path : Bytes} (order : ps.map Proof.path = paths c addr claims)
    (mem : h ∈ claims) (loc : addressOf c addr h.query = some path) :
    ∃ data, opening ps path = some data := by
  have key : path ∈ ps.map Proof.path := by
    rw [order]
    exact member _ (List.mem_filterMap.mpr ⟨h,mem,loc⟩)
  obtain ⟨p,atP,same⟩ := List.mem_map.mp key
  unfold opening
  cases found : ps.find? (fun a => decide (a.path = path)) with
  | some a => exact ⟨a.answer.result,rfl⟩
  | none => simp [List.find?_eq_none] at found; exact (found p atP same).elim

theorem accepted (trust : Trust db ps) :
    check c owner addr (commitment db) claims ps = true ↔
    ps.map Proof.path = paths c addr claims ∧ verified (commitment db) ps = true ∧
      All c owner addr db claims := by
  constructor
  · intro ok
    have proof := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    exact ⟨(bound trust ok).1,proof,(bound trust ok).2.2⟩
  rintro ⟨order,valid,agree⟩
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨order,valid⟩,?_⟩
  intro h mem
  obtain ⟨allowed,path,_,v,loc,found,result,same⟩ := inspected.mp (agree h mem)
  obtain ⟨data,hit⟩ := covered order mem loc
  have actualRead := StateJournal.opened trust.fits valid trust.safe path data hit
  have equal := actualRead.symm.trans (Option.some.inj found)
  rw [equal] at hit
  exact inspected.mpr ⟨allowed,path,_,v,loc,hit,result,same⟩

end SoraSwap.CodeC10Cells
