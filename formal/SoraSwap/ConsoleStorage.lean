/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FieldNames
import SoraSwap.StorageHistory

/-!
Console snapshots before serialization. A public comparison discards
classified entries entirely, including their names and positions. Other
names retain their spelling and order. Lowercasing, scalar rendering,
receipt metadata, statuses, bookmarks and proof lookups are host inputs.
-/
namespace SoraSwap.ConsoleStorage
open Persistence (Value)
open StorageHistory (Event)
open Privacy.Source (traderWrites)

abbrev Fields := List (String × Value)

def normalize (lower : String → String) (key : String) : String :=
  FieldNames.project (lower key)

def strip (lower : String → String) : Value → Value
  | .leaf s => .leaf s
  | .array xs => .array (xs.map fun x => strip lower x)
  | .object rs =>
    .object ((rs.map fun r => (r.1,strip lower r.2)).filter (Persistence.visible (normalize lower)))
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  · rename_i mem
    have := List.sizeOf_lt_of_mem mem
    omega
  · rename_i mem
    have := List.sizeOf_lt_of_mem mem
    cases r
    simp at *
    omega

def publicFields (lower : String → String) (rs : Fields) : Fields :=
  (rs.map fun r => (r.1,strip lower r.2)).filter (Persistence.visible (normalize lower))

variable (lower : String → String)

theorem omitted {field key : String} (value : Value) (tail : Fields)
    (secret : key ∈ Privacy.Source.requestKeys)
    (spelling : FieldNames.Spelling key.toList (lower field).toList) :
    publicFields lower ((field,value) :: tail) = publicFields lower tail := by
  have canonical : normalize lower field = key :=
    FieldNames.normalized (by simp [FieldNames.names,secret]) spelling
  simp [publicFields,Persistence.visible,canonical,Privacy.key_policy.2.1,secret]

theorem preview (depth : Nat) (v : Value) :
    Persistence.preview (normalize lower) depth (strip lower v) =
      Persistence.preview (normalize lower) depth v := by
  induction depth generalizing v with
  | zero => cases v <;> simp [strip,Persistence.preview]
  | succ depth ih =>
    cases v with
    | leaf => simp [strip,Persistence.preview]
    | array => simp [strip,Persistence.preview,Function.comp_def,ih]
    | object rs =>
      simp only [strip,Persistence.preview,List.filter_map,List.filter_filter,List.map_take,
        List.map_map,Function.comp_def,Persistence.visible,Bool.and_self,ih]
      rfl

theorem history (rs : Fields) :
    Persistence.history (normalize lower) (publicFields lower rs) =
      Persistence.history (normalize lower) rs := by
  refine Prod.ext ?_ ?_
  · simp only [Persistence.history,publicFields,List.filter_map,List.map_map,List.filter_filter,
      Persistence.visible,Function.comp_def,Bool.and_self]
  · have same := preview lower Privacy.Source.previewDepth (.object rs)
    rw [strip] at same
    exact same


/-- A pending call persists only its public identity. After obtaining a
    hash the public envelope also accounts for the submission flag,
    authority, gas limit and extracted bridge identifiers. -/
structure Record where
  envelope : String
  hash : Option String
  request : Fields

abbrev Stored := String × Option (String × List String × Value)
abbrev Serialize := List Stored → String

def Record.saved (r : Record) : Stored :=
  (r.envelope,r.hash.map fun hash => (hash,Persistence.history (normalize lower) r.request))

def Record.erase (r : Record) : Record :=
  {r with request := if r.hash.isSome then publicFields lower r.request else []}

theorem saved (r : Record) : (r.erase lower).saved lower = r.saved lower := by
  cases h : r.hash <;> simp [Record.erase,Record.saved,h,history]

structure Snapshot where
  recent : List Record
  statuses : String
  bookmarks : String
  lookups : String

def Snapshot.erase (s : Snapshot) : Snapshot :=
  {s with recent := s.recent.map (Record.erase lower)}

def Snapshot.read (encode : Serialize) (s : Snapshot) : String → String
  | "state.local.recentRequests" => encode (s.recent.map (Record.saved lower))
  | "state.local.transactionStatuses" => s.statuses
  | "state.local.bridgeBookmarks" => s.bookmarks
  | "state.local.proofLookups" => s.lookups
  | _ => ""

theorem read (encode : Serialize) (s : Snapshot) :
    (s.erase lower).read lower encode = s.read lower encode := by
  funext key
  unfold Snapshot.read
  split <;> simp [Snapshot.erase,Function.comp_def,saved]

/-- Inputs at each persistence boundary. The public schedule includes
    the order of retained records and which saves or clears take place. -/
inductive Action where
  | console (s : Snapshot)
  | clearConsole (prior : Snapshot)
  | select (who : StorageHistory.Scope)
  | save (receipts : List Privacy.Receipt)
  | prefer (i : Fin traderWrites.length) (state : String → String)
  | clear (next : StorageHistory.Scope)

def event (encode : Serialize) : Action → Event
  | .console s => .console (s.read lower encode)
  | .clearConsole s => .clearConsole (s.read lower encode)
  | .select who => .select who
  | .save rs => .save rs
  | .prefer i state => .prefer i state
  | .clear next => .clear next

inductive Same : Action → Action → Prop where
  | console {s t : Snapshot} (same : s.erase lower = t.erase lower) : Same (.console s) (.console t)
  | clearConsole {s t : Snapshot} (bookmarks : s.bookmarks = t.bookmarks) (lookups : s.lookups = t.lookups) :
      Same (.clearConsole s) (.clearConsole t)
  | select (who) : Same (.select who) (.select who)
  | save {rs ts} (same : StorageHistory.visible rs = StorageHistory.visible ts) : Same (.save rs) (.save ts)
  | prefer (i : Fin traderWrites.length) {a b : String → String}
      (same : a traderWrites[i].2 = b traderWrites[i].2) : Same (.prefer i a) (.prefer i b)
  | clear (next) : Same (.clear next) (.clear next)

def Aligned : List Action → List Action → Prop
  | [], [] => True
  | a :: xs, b :: ys => Same lower a b ∧ Aligned xs ys
  | _, _ => False

theorem related (encode : Serialize) {a b : Action} (same : Same lower a b) :
    StorageHistory.Related (event lower encode a) (event lower encode b) := by
  cases same with
  | @console s t eq =>
    apply StorageHistory.Related.console
    intro p _
    rw [← read lower encode s,← read lower encode t,eq]
  | clearConsole bookmarks lookups => exact .clearConsole bookmarks lookups
  | select who => exact .select who
  | save reminders => exact .save reminders
  | prefer i selected => exact .prefer i selected
  | clear next => exact .clear next

theorem aligned (encode : Serialize) {xs ys : List Action} (h : Aligned lower xs ys) :
    StorageHistory.Aligned (xs.map (event lower encode)) (ys.map (event lower encode)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> exact h
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys => exact ⟨related lower encode h.1, ih h.2⟩

theorem raw (encode : Serialize) (trades : StorageHistory.Encode) {s t : StorageHistory.Browser}
    {xs ys : List Action} (start : StorageHistory.Agree s t) (same : Aligned lower xs ys) :
    let left := xs.map (event lower encode)
    let right := ys.map (event lower encode)
    StorageHistory.observations trades s left = StorageHistory.observations trades t right ∧
      ∀ i, (StorageHistory.run trades s (left.take i)).store =
        (StorageHistory.run trades t (right.take i)).store :=
  StorageHistory.raw trades start (aligned lower encode same)

end SoraSwap.ConsoleStorage
