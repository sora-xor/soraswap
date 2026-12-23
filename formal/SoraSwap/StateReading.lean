/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StateCell
import SoraSwap.StateCompare
import SoraSwap.AmountPrivacy

/-! The only witness for a state observation is an event number. Values
    are computed from the scoped bytes. There is no caller-provided result
    or catch-all lookup on failure. -/
namespace SoraSwap.StateReading
open StateRoot (Bytes Word)
open StateCell (Codec Slot)
open StateJournal (Event Image Valid)
open StateCompare (payments point sample)
open AssetValues (Value)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)

deriving instance DecidableEq for Ticket

structure Query where
  op : Nat
  label : String
  key : Option Value
  deriving DecidableEq

structure Selection where
  query : Query
  event : Nat

structure Frame where
  ticket : Ticket
  events : List Event
  selectors : List Selection

def lookup (c : Codec) (t : Ticket) (es : List Event) (q : Query) (i : Nat) :
    Option (Option Value) := do
  let s ← StateCell.select t.contract q.label q.key
  let path ← StateCell.path c t.address s.field.name q.key
  let raw ← sample es i q.op path
  StateCell.decode c s raw

def coherent (t : Ticket) (a b : Selection) :=
  let slot := fun (s : Selection) =>
    (StateCell.select t.contract s.query.label s.query.key).map fun x => x.field.name
  decide (a.query.op = b.query.op → a.query.key = b.query.key → slot a = slot b → a.event = b.event)

def ready (c : Codec) (f : Frame) :=
  decide (f.selectors.map Selection.query).Nodup &&
  f.selectors.all fun a =>
    (lookup c f.ticket f.events a.query a.event).isSome && f.selectors.all (coherent f.ticket a)

def get (c : Codec) (f : Frame) (q : Query) : Option (Option Value) := do
  let a ← f.selectors.find? fun a => decide (a.query = q)
  lookup c f.ticket f.events q a.event

def external (label : String) :=
  decide (label ∈ ["context::block_height()", "trigger.escrow_id", "scan.position_id", "scan.twamm_slot"])

abbrev Controls := Ticket → String → Nat → Option Value

def read (c : Codec) (fs : List Frame) (t : Ticket) (addr : String) (q : Query) := do
  let f ← fs.find? fun (f : Frame) => decide (f.ticket = t ∧ t.address = addr)
  get c f q

def resolve {n : Nat} (c : Codec) (controls : Controls) (fs : List Frame) (ρ : Resolution n) :
    Resolution n :=
  { ρ with storage := { ρ.storage with
    amountAt := fun t a label key i => read c fs t a ⟨i,label,some key⟩
    observed := fun t a label i =>
      if external label then
        if t.address = a then controls t label i else none
      else (read c fs t a ⟨i,label,none⟩).join } }

variable {n : Nat} {c : Codec} {controls : Controls} {f : Frame} {fs : List Frame}
    {t : Ticket} {addr : String} {q : Query} {i : Nat} {v : Option Value} {es : List Event}
    {s : Image} {ρ : Resolution n}

structure Origin (c : Codec) (t : Ticket) (s : Image) (es : List Event)
    (q : Query) (i : Nat) (v : Option Value) : Prop where
  source : ∃ slot path before e after raw,
    StateCell.select t.contract q.label q.key = some slot ∧
    StateCell.path c t.address slot.field.name q.key = some path ∧
    es = before ++ e :: after ∧ before.length = i ∧ e ≠ .payment ∧
    payments before ≤ q.op ∧ q.op < payments es ∧ point e = some (path,raw) ∧
    StateJournal.apply (before.foldl StateJournal.apply s) e path = raw ∧
    StateCell.decode c slot raw = some v ∧ (v = none ↔ raw = none) ∧
    ∀ j w, StateCompare.candidate es j q.op path = some w → w = raw

theorem origin (valid : Valid s es) (ok : lookup c t es q i = some v) :
    Origin c t s es q i v := by
  simp only [lookup,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨slot,one,path,two,raw,three,decoded⟩ := ok
  obtain ⟨before,e,after,eq,len,diff,early,bound,pointAt,image⟩ := StateCompare.sampled valid three
  refine ⟨slot,path,before,e,after,raw,one,two,eq,len,diff,early,bound,pointAt,image,decoded,?_,
    fun _ _ other => StateCompare.determined three other⟩
  rw [← StateCell.missing (c := c) (s := slot),decoded,Option.some.injEq]

theorem selected (ok : read c fs t addr q = some v) :
    ∃ f ∈ fs, f.ticket = t ∧ t.address = addr ∧
      ∃ a ∈ f.selectors, a.query = q ∧ lookup c t f.events q a.event = some v := by
  simp only [read,get,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨f,hit,a,found,ok⟩ := ok
  have matchT := List.find?_some hit
  obtain ⟨rfl,equal⟩ := of_decide_eq_true matchT
  have reach := List.find?_some found
  exact ⟨f,List.mem_of_find?_eq_some hit,rfl,equal,a,List.mem_of_find?_eq_some found,
    of_decide_eq_true reach,ok⟩

theorem same_record {a b : Selection} {u w : Slot}
    (ok : ready c f = true) (one : a ∈ f.selectors) (two : b ∈ f.selectors)
    (left : StateCell.select f.ticket.contract a.query.label a.query.key = some u)
    (right : StateCell.select f.ticket.contract b.query.label b.query.key = some w)
    (op : a.query.op = b.query.op) (key : a.query.key = b.query.key)
    (field : u.field.name = w.field.name) : a.event = b.event := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ one
  have j := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ two
  simp only [coherent,decide_eq_true_eq,left,right,Option.map_some] at j
  exact j op key (congrArg some field)

theorem scalar {label : String} {x : Value} (localKey : external label = false)
    (ok : (resolve c controls fs ρ).storage.observed t addr label i = some x) :
    read c fs t addr ⟨i,label,none⟩ = some (some x) := by
  simp only [resolve,localKey,Bool.false_eq_true,ite_false] at ok
  cases h : read c fs t addr ⟨i,label,none⟩ <;> simp [h] at ok ⊢
  exact ok

theorem independent (ρ τ : Resolution n) (c : Codec) (controls : Controls) (fs : List Frame) :
    resolve c controls fs (AmountPrivacy.replace ρ τ) = resolve c controls fs ρ := by
  rfl

theorem private_controls {left right : Controls}
    (same : ∀ t label i, external label = true → left t label i = right t label i) :
    resolve c left fs ρ = resolve c right fs ρ := by
  have eq : (fun (t : Ticket) a label i =>
      if external label then if t.address = a then left t label i else none
      else (read c fs t a ⟨i,label,none⟩).join) =
      (fun (t : Ticket) a label i =>
      if external label then if t.address = a then right t label i else none
      else (read c fs t a ⟨i,label,none⟩).join) := by
    funext t a label i
    cases h : external label <;> simp [same t label i,h]
  unfold resolve
  rw [eq]

end SoraSwap.StateReading
