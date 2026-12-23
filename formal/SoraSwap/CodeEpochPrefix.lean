/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochScan
import SoraSwap.CodeEpochCapacity

/-!
Interpret a sequence of C10 loop passes. Each iteration has its own
answer environment and private return, even when the call PC repeats.
The interpreter consumes the *decoded* carry, update and return forms.
The reference search reads the ordered book, including settled orders.
-/
namespace SoraSwap.CodeEpochPrefix
open CodeEpochMachine (Host Event Cell)
open CodeEpochBlocks (Program load)
open CodeEpochScan (Case Pass host spec execute agrees carried increase increment)
open CodeC10Policy (Loaded)
open AuctionSettlement (Slot Epoch)
open AuctionSettlement.Projection (capacity prior crosses)

structure Item where
  id : Nat
  epoch : Nat
  slot : Slot

structure Search where
  key : Nat
  epoch : Nat
  first : Nat
  bid : Bool
  market : Epoch
  index : Nat → Option Item

/-- Order IDs are abstract equality classes of names. The word compared
with the settled side is the row's own side when it accepts the price. -/
def branch (s : Search) (o : Slot) : Case :=
  if o.status = 2 then .cancelled
  else .crosses true (o.bid == s.bid && crosses s.market o)

def which (s : Search) (i : Nat) : Case :=
  if i < 64 then
    match s.index (s.first+i) with
    | none => .missing
    | some row =>
      if row.id = s.key then .found
      else if row.epoch = s.epoch then branch s row.slot
      else .wrongEpoch
  else .exhausted

structure Answers where
  reply : Nat → Host
  amount : Nat → Option Nat

inductive Reached (s : Search) : Nat → Prop
  | start : Reached s 0
  | next {i r} : Reached s i → i < 64 → s.index (s.first+i) = some r →
      r.id ≠ s.key → r.epoch = s.epoch → Reached s (i+1)

structure Faithful (s : Search) (a : Answers) : Prop where
  reads : ∀ i, Reached s i → agrees (host (which s i)) (a.reply i) (spec (which s i))
  result : ∀ i row, Reached s i → i < 64 → s.index (s.first+i) = some row →
    row.id ≠ s.key → row.epoch = s.epoch →
    row.slot.status ≠ 2 → row.slot.bid = s.bid → crosses s.market row.slot = true →
    a.amount i = some (capacity s.market row.slot)

def update (amount : Option Nat) (sum : Nat) (v : Cell) : Option Nat :=
  if v = carried then some sum else
  if v = increase then amount.map (sum + ·) else none

def run (body : Program) (a : Answers) : Nat → Nat → Nat → Option Nat
  | 0,_,_ => none
  | fuel+1,i,sum => do
    let pass ← execute body (a.reply i)
    match pass.exit with
    | .abort _ => none
    | .found v => if v = carried then some sum else none
    | .again j v =>
      guard (j = increment)
      run body a fuel (i+1) (← update (a.amount i) sum v)

/-- A successful search returns exactly the slots before the first hit.
    A missing, foreign or out-of-range earlier row rejects the entire lookup. -/
def search (s : Search) : Nat → Nat → Option (List Slot)
  | 0,_ => none
  | fuel+1,i => do
    guard (i < 64)
    let row ← s.index (s.first+i)
    if row.id = s.key then return []
    guard (row.epoch = s.epoch)
    return row.slot :: (← search s fuel (i+1))

def share (s : Search) (o : Slot) :=
  if o.status ≠ 2 ∧ o.bid = s.bid ∧ crosses s.market o then capacity s.market o else 0

variable {x : Loaded} {s : Search} {a : Answers} {i fuel sum : Nat} {o : Slot} {row : Item}

theorem step (ok : CodeEpochImage.Checked x) (answers : Faithful s a) (range : Reached s i) :
    execute (load x.file) (a.reply i) = some (spec (which s i)) :=
  CodeEpochScan.actual ok _ (answers.reads i range)

theorem carry (answers : Faithful s a) (reached : Reached s i)
    (bound : i < 64) (read : s.index (s.first+i) = some row)
    (other : row.id ≠ s.key) (same : row.epoch = s.epoch) :
    ∃ v, (spec (branch s row.slot)).exit = .again increment v ∧
      update (a.amount i) sum v = some (sum + share s row.slot) := by
  by_cases cancelled : row.slot.status = 2
  · exact ⟨carried,by simp [branch,cancelled,spec],by simp [update,share,cancelled]⟩
  by_cases side : row.slot.bid = s.bid
  · cases cross : crosses s.market row.slot with
    | false =>
      exact ⟨carried,by simp [branch,cancelled,side,cross,spec],
        by simp [update,share,cross]⟩
    | true =>
      have value := answers.result i row reached bound read other same cancelled side cross
      have different : increase ≠ carried := by decide
      exact ⟨increase,by simp [branch,cancelled,side,cross,spec],
        by simp [update,share,cancelled,side,cross,value,different]⟩
  · have other : (row.slot.bid == s.bid) = false := beq_eq_false_iff_ne.mpr side
    exact ⟨carried,by simp [branch,cancelled,other,spec],by simp [update,share,side]⟩

theorem refinement (ok : CodeEpochImage.Checked x) (answers : Faithful s a) (limit : Reached s i) :
    run (load x.file) a fuel i sum =
      (search s fuel i).map (fun pre => sum + prior s.market s.bid pre) := by
  induction fuel generalizing i sum with
  | zero => rfl
  | succ fuel ih =>
    rw [run,step ok answers limit,search]
    by_cases bound : i < 64
    · cases read : s.index (s.first+i) with
      | none => simp [which,bound,read,spec,CodeEpochScan.corrupt,guard]
      | some row =>
        by_cases found : row.id = s.key
        · simp [which,bound,read,found,spec,guard,prior]
        by_cases same : row.epoch = s.epoch
        · obtain ⟨v,next,value⟩ := carry (sum := sum) answers limit bound read found same
          simp [which,bound,read,found,same,guard,next,value,ih (i := i+1) (.next limit bound read found same)]
          cases search s fuel (i+1) <;> simp [share,prior,Nat.add_assoc]
        · simp [which,bound,read,found,same,spec,CodeEpochScan.corrupt,guard]
          rfl
    · simp [which,bound,spec,CodeEpochScan.corrupt,guard]
      rfl

def scan (body : Program) (a : Answers) := run body a 65 0 0

theorem correct (ok : CodeEpochImage.Checked x) (answers : Faithful s a) :
    scan (load x.file) a = (search s 65 0).map (prior s.market s.bid) := by
  rw [scan,refinement ok answers .start]
  simp

/-- A constructive description of the first hit. The queried order
    itself has already passed its own epoch test in the caller. -/
inductive Located (s : Search) : Nat → List Slot → Prop
  | here {i r} : i < 64 → s.index (s.first+i) = some r → r.id = s.key → Located s i []
  | earlier {i r rest} : i < 64 → s.index (s.first+i) = some r → r.id ≠ s.key →
      r.epoch = s.epoch → Located s (i+1) rest → Located s i (r.slot::rest)

variable {pre : List Slot}

theorem index (hit : Located s i pre) :
    i + pre.length < 64 ∧ ∃ t, s.index (s.first + (i + pre.length)) = some t ∧ t.id = s.key := by
  induction hit with
  | here range found name => exact ⟨range,_,found,name⟩
  | earlier _ _ _ _ _ ih =>
    rw [List.length_cons,show ∀ a b : Nat, a + (b+1) = a+1+b from fun a b => by omega]
    exact ih

theorem sound (ok : search s fuel i = some pre) : Located s i pre := by
  induction fuel generalizing i pre with
  | zero => contradiction
  | succ fuel ih =>
    rw [search] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,limit,r,read,step⟩ := ok
    have bound : i < 64 := by
      by_cases h : i < 64
      · exact h
      simp [guard,h] at limit
    by_cases same : r.id = s.key
    · simp [same] at step
      subst pre
      exact .here bound read same
    simp only [same,↓reduceIte,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at step
    obtain ⟨_,check,rest,found,rfl⟩ := step
    have epoch : r.epoch = s.epoch := by
      by_cases h : r.epoch = s.epoch
      · exact h
      simp [guard,h] at check
    exact .earlier bound read same epoch (ih found)

theorem complete (hit : Located s i pre) (enough : pre.length < fuel) :
    search s fuel i = some pre := by
  induction hit generalizing fuel with
  | here bound read name =>
    cases fuel with
    | zero => omega
    | succ => simp [search,guard,bound,read,name]
  | earlier bound read other same _ ih =>
    rw [List.length_cons] at enough
    cases fuel with
    | zero => omega
    | succ f => simp [search,guard,bound,read,other,same,ih (fuel := f) (by omega)]

theorem exact (ok : CodeEpochImage.Checked x) (answers : Faithful s a) {v : Nat} :
    scan (load x.file) a = some v ↔
      ∃ pre, Located s 0 pre ∧ v = prior s.market s.bid pre := by
  rw [correct ok answers,Option.map_eq_some_iff]
  constructor
  · rintro ⟨slots,got,rfl⟩
    exact ⟨_,sound got,rfl⟩
  · rintro ⟨slots,hit,rfl⟩
    have bound := (index hit).1
    exact ⟨_,complete hit (by omega),rfl⟩

theorem noHit (ok : CodeEpochImage.Checked x) (answers : Faithful s a)
    (miss : ∀ j, j < 64 → ∀ t, s.index (s.first + j) = some t → t.id ≠ s.key) :
    scan (load x.file) a = none := by
  cases eq : scan (load x.file) a with
  | none => rfl
  | some v =>
    obtain ⟨_,hit,_⟩ := (exact ok answers).mp eq
    obtain ⟨bound,t,read,found⟩ := index hit
    exact False.elim (miss _ bound t read found)

end SoraSwap.CodeEpochPrefix
