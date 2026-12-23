/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Persistence

/-!
Histories of successful browser storage operations in a single tab.
The trader persists all sessions together. Scope separation concerns the
records selected for one session, never readers of the whole storage key.
A save supplies the complete new list for the session being updated.
See STORAGE.md for serialization, reload and concurrency assumptions.
-/
namespace SoraSwap.StorageHistory

open Privacy (Receipt pending)
open Privacy.Source (tradeScope traderWrites consoleWrites sessionKey)
open Persistence (Store Slot slots traderReset consoleReset)

structure Scope where
  environment : String
  chain : String
  torii : String
  authority : String
  deriving DecidableEq

/-- Components are already encoded, including any null array elements. -/
def Scope.read (who : Scope) : String → String
  | "env?.name" => who.environment
  | "env?.chain_fingerprint?.chain" => who.chain
  | "env?.torii_url" => who.torii
  | "currentAuthority()" => who.authority
  | _ => ""

def Scope.key (who : Scope) := tradeScope.map who.read

theorem key_eq (a b : Scope) : a.key = b.key ↔ a = b := by
  cases a
  cases b
  simp [Scope.key, tradeScope, Scope.read]

abbrev Row := List String × List (String × String)
abbrev Session := Scope × List Receipt
abbrev Encode := List Row → String

/-- The outer session supplies the scope even if a receipt has other metadata. -/
def bind (who : Scope) (r : Receipt) : Receipt := {r with scope := who.read}
def snapshot (who : Scope) (rs : List Receipt) := pending (rs.map (bind who))
def pack (ss : List Session) := ss.flatMap fun x => snapshot x.1 x.2

theorem flatten (ss : List Session) :
    pack ss = pending (ss.flatMap fun x => x.2.map (bind x.1)) := by
  induction ss with
  | nil => rfl
  | cons x ss ih =>
    simp only [pack, snapshot, pending] at *
    rw [List.flatMap_cons, List.flatMap_cons, List.filter_append, List.map_append, ih]

/-- Preserve insertion order as in Map.values(). Only one value exists per
    key in a real Map. Dropping duplicate old bindings also handles arbitrary
    initial lists when a session is replaced. -/
def put (who : Scope) (rs : List Receipt) : List Session → List Session
  | [] => [(who, rs)]
  | x :: xs =>
    if x.1 = who then (who, rs) :: xs.filter (fun y => !decide (y.1 = who))
    else x :: put who rs xs

def matching (who : Scope) (rows : List Row) :=
  rows.filter fun row => decide (row.1 = who.key)

private theorem parts (who : Scope) (x : Session) (ss : List Session) :
    matching who (pack (x :: ss)) =
      (if x.1 = who then snapshot x.1 x.2 else []) ++ matching who (pack ss) := by
  have selected : matching who (snapshot x.1 x.2) =
      if x.1 = who then snapshot x.1 x.2 else [] := by
    unfold matching
    split
    · rename_i same
      apply List.filter_eq_self.mpr
      intro row mem
      obtain ⟨r, h, rfl⟩ := List.mem_map.mp mem
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
      exact decide_eq_true (show x.1.key = who.key from congrArg Scope.key same)
    · rename_i diff
      apply List.filter_eq_nil_iff.mpr
      intro row mem
      obtain ⟨r, h, rfl⟩ := List.mem_map.mp mem
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
      exact fun yes => diff ((key_eq _ _).mp (of_decide_eq_true yes))
  rw [show pack (x :: ss) = snapshot x.1 x.2 ++ pack ss by simp [pack]]
  rw [← selected, matching, List.filter_append]
  rfl

private theorem drop_old (watch who : Scope) (ss : List Session) :
    matching watch (pack (ss.filter fun x => !decide (x.1 = who))) =
      if who = watch then [] else matching watch (pack ss) := by
  induction ss with
  | nil => simp [pack, matching]
  | cons x ss ih =>
    by_cases same : x.1 = who
    · by_cases eq : who = watch
      · subst watch
        simp [same, ih]
      · simp [same, ih, parts, eq]
    · by_cases eq : who = watch
      · subst watch
        simp [same, ih, parts]
      · simp [same, ih, parts, eq]

theorem replace (watch who : Scope) (rs : List Receipt) (ss : List Session) :
    matching watch (pack (put who rs ss)) =
      if who = watch then snapshot who rs else matching watch (pack ss) := by
  induction ss with
  | nil => simp [put, parts, show matching watch (pack []) = [] from rfl]
  | cons x ss ih =>
    by_cases same : x.1 = who
    · by_cases eq : who = watch <;> simp [put, same, parts, drop_old, eq]
    · by_cases eq : who = watch
      · subst watch
        simp [put, same, parts, ih]
      · simp [put, same, parts, ih, eq]

/-! ## Writes to the actual storage slots -/

structure Browser where
  selected : Scope
  sessions : List Session
  store : Store

/-- Selection and preference writes are separate. The scope supplied to
    clear is the selection *after* resetting the trader controls. -/
inductive Event where
  | select (who : Scope)
  | save (rs : List Receipt)
  | prefer (i : Fin traderWrites.length) (state : String → String)
  | console (state : String → String)
  | clear (next : Scope)
  | clearConsole (prior : String → String)

def selection (current : Scope) : Event → Scope
  | .select who | .clear who => who
  | _ => current

def sessions (s : Browser) : Event → List Session
  | .save rs => put s.selected rs s.sessions
  | .clear _ => []
  | _ => s.sessions

def payload (encode : Encode) (rows : List Row) :=
  if rows.isEmpty then none else some (encode rows)

abbrev Writes := List (Slot × Option String)

def writes (encode : Encode) (s : Browser) : Event → Writes
  | .select _ => []
  | .save rs => [(.tab sessionKey, payload encode (pack (put s.selected rs s.sessions)))]
  | .prefer i state =>
    let pair := traderWrites[i]
    [(.persistent pair.1, some (state pair.2))]
  | .console state => consoleWrites.map fun p => (.persistent p.1, some (state p.2))
  | .clear _ => traderReset
  | .clearConsole prior => consoleReset prior

def step (encode : Encode) (s : Browser) (e : Event) : Browser :=
  ⟨selection s.selected e, sessions s e, Persistence.run s.store (writes encode s e)⟩

def run (encode : Encode) (s : Browser) (xs : List Event) := xs.foldl (step encode) s

/-- Start with an empty tab and map, or at a previously synchronized point.
    Successful persistence and successful clearing both resynchronize any tab. -/
def Synced (encode : Encode) (s : Browser) :=
  s.store (.tab sessionKey) = payload encode (pack s.sessions)

variable {encode : Encode} {s t : Browser}

theorem saved (encode : Encode) (s : Browser) (rs : List Receipt) :
    Synced encode (step encode s (.save rs)) := by
  simp [Synced, step, writes, sessions, Persistence.run]

theorem reset (encode : Encode) (s : Browser) (next : Scope) :
    Synced encode (step encode s (.clear next)) := by
  exact Persistence.trader_cleared s.store _ (.head _)

theorem synced (ok : Synced encode s) (xs : List Event) : Synced encode (run encode s xs) := by
  induction xs generalizing s with
  | nil => exact ok
  | cons x xs ih =>
    apply ih
    cases x with
    | save rs => exact saved _ _ _
    | clear next => exact reset _ _ _
    | select | console | clearConsole | prefer => exact ok

/-! ## What a single scope can see in the persisted reminders -/

/-- Record complete writes for one scope, plus global trader clears. -/
def changes (watch active : Scope) : List Event → List (List Row)
  | [] => []
  | e :: rest =>
    let later := changes watch (selection active e) rest
    match e with
    | .save rs => if active = watch then snapshot active rs :: later else later
    | .clear _ => [] :: later
    | _ => later

def latest (prior : List Row) (xs : List (List Row)) := xs.foldl (fun _ x => x) prior

theorem projection (encode : Encode) (watch : Scope) (s : Browser) (xs : List Event) :
    matching watch (pack (run encode s xs).sessions) =
      latest (matching watch (pack s.sessions)) (changes watch s.selected xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [show run encode s (x :: xs) = run encode (step encode s x) xs from rfl, ih]
    cases x with
    | save rs =>
      by_cases same : s.selected = watch <;>
        simp [step, sessions, replace, changes, same, latest]
    | select | clear | console | clearConsole | prefer => rfl

def readTab (decode : String → List Row) (s : Browser) :=
  ((s.store (.tab sessionKey)).map decode).getD []

def reminders (decode : String → List Row) (watch : Scope) (s : Browser) :=
  matching watch (readTab decode s)

variable {decode : String → List Row}

/-- Only the serialized, nonempty rows written on this run need to round-trip. -/
def Roundtrip (encode : Encode) (decode : String → List Row) (s : Browser) :=
  let rows := pack s.sessions
  rows ≠ [] → decode (encode rows) = rows

theorem persisted (ok : Synced encode s) (watch : Scope) (xs : List Event)
    (codec : Roundtrip encode decode (run encode s xs)) :
    reminders decode watch (run encode s xs) =
      latest (matching watch (pack s.sessions)) (changes watch s.selected xs) := by
  rw [← projection encode, reminders, readTab, show
    (run encode s xs).store (.tab sessionKey) = _ from synced ok xs]
  unfold payload
  unfold Roundtrip at codec
  cases h : pack (run encode s xs).sessions with
  | nil => rfl
  | cons row rest =>
    rw [h] at codec
    exact congrArg (matching watch) (codec (List.cons_ne_nil _ _))

/-- Other sessions, writes, switches and serialized preferences may differ.
    The observer filters the shared tab key by exact scope after decoding. -/
theorem separated (watch : Scope) (a : Synced encode s) (b : Synced encode t)
    (xs ys : List Event)
    (left : Roundtrip encode decode (run encode s xs))
    (right : Roundtrip encode decode (run encode t ys))
    (start : matching watch (pack s.sessions) = matching watch (pack t.sessions))
    (same : changes watch s.selected xs = changes watch t.selected ys) :
    reminders decode watch (run encode s xs) = reminders decode watch (run encode t ys) := by
  rw [persisted a watch xs left, persisted b watch ys right, start, same]

private def LastSave (watch active : Scope) (xs : List Event) (row : Row) :=
  ∃ left rs right, xs = left ++ .save rs :: right ∧ left.foldl selection active = watch ∧
    changes watch watch right = [] ∧ row ∈ snapshot watch rs

private theorem origin (watch : Scope) (row : Row) (xs : List Event)
    (active : Scope) (prior : List Row)
    (mem : row ∈ latest prior (changes watch active xs)) :
    (row ∈ prior ∧ changes watch active xs = []) ∨ LastSave watch active xs row := by
  induction xs generalizing active prior with
  | nil => exact .inl ⟨mem, rfl⟩
  | cons e xs ih =>
    let next := match e with
      | .save rs => if active = watch then snapshot active rs else prior
      | .clear _ => []
      | _ => prior
    have later : row ∈ latest next (changes watch (selection active e) xs) := by
      cases e with
      | save rs =>
        by_cases same : active = watch <;>
          simpa [next, changes, same, latest] using mem
      | _ => exact mem
    rcases ih _ _ later with ⟨found, noMore⟩ | ⟨left,rs,right,split,selected,last,seen⟩
    · cases e with
      | save rs =>
        by_cases same : active = watch
        · subst active
          exact .inr ⟨[], rs, xs, rfl, rfl, noMore, by simpa [next] using found⟩
        · exact .inl ⟨by simpa [next, same] using found, by simp [changes, same, noMore]⟩
      | clear => exact False.elim (List.not_mem_nil found)
      | _ => exact .inl ⟨found, noMore⟩
    · exact .inr ⟨e :: left, rs, right, by rw [split, List.cons_append], selected, last, seen⟩

private theorem changes_append (watch active : Scope) (xs ys : List Event) :
    changes watch active (xs ++ ys) =
      changes watch active xs ++ changes watch (xs.foldl selection active) ys := by
  induction xs generalizing active with
  | nil => rfl
  | cons e xs ih =>
    cases e with
    | save rs => by_cases same : active = watch <;> simp [changes, ih, same]
    | _ => simp [changes, ih]

/-- After a successful trader clear, exactly the unresolved records in the
    last matching save can occur. The prefix may include other clears and
    the initial tab can contain arbitrary data. -/
theorem after_clear (s : Browser) (next watch : Scope) (xs : List Event) (row : Row)
    (codec : Roundtrip encode decode (run encode s (.clear next :: xs))) :
    row ∈ reminders decode watch (run encode s (.clear next :: xs)) ↔
      ∃ left rs right r, xs = left ++ .save rs :: right ∧
        left.foldl selection next = watch ∧ changes watch watch right = [] ∧
        r ∈ rs ∧ r.resolved = false ∧ Privacy.stored (bind watch r) = row := by
  change row ∈ reminders decode watch (run encode (step encode s (.clear next)) xs) ↔ _
  rw [persisted (reset encode s next) watch xs codec]
  change row ∈ latest [] (changes watch next xs) ↔ _
  constructor
  · intro mem
    obtain ⟨left,rs,right,split,selected,last,seen⟩ :=
      (origin _ _ _ _ _ mem).resolve_left (fun h => List.not_mem_nil h.1)
    obtain ⟨item,hit,unresolved,same⟩ := (Privacy.pending_membership _ _).mp seen
    obtain ⟨r,belongs,rfl⟩ := List.mem_map.mp hit
    exact ⟨left,rs,right,r,split,selected,last,belongs,unresolved,same⟩
  · rintro ⟨left,rs,right,r,rfl,selected,last,belongs,unresolved,same⟩
    rw [changes_append, selected, changes]
    simp only [selection, last, ite_true, latest, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact (Privacy.pending_membership _ _).mpr
      ⟨bind watch r, List.mem_map.mpr ⟨r, belongs, rfl⟩, unresolved, same⟩

/-! ## Changes to unselected receipt fields -/

abbrev Edit := Receipt → String → String

def editSession (f : Edit) (x : Session) : Session :=
  (x.1, x.2.map (Persistence.changeDetails f))

def editEvent (f : Edit) : Event → Event
  | .save rs => .save (rs.map (Persistence.changeDetails f))
  | e => e

def editBrowser (f : Edit) (s : Browser) : Browser :=
  {s with sessions := s.sessions.map (editSession f)}

theorem hidden_snapshot (f : Edit) (who : Scope) (rs : List Receipt) :
    snapshot who (rs.map (Persistence.changeDetails f)) = snapshot who rs := by
  unfold snapshot pending
  simp only [List.filter_map, List.map_map]
  apply List.map_congr_left
  intro r _
  apply (Privacy.pending_projection _ _).mpr
  cases h : r.hasHash <;> simp [bind, Persistence.changeDetails, h]

private theorem hidden_pack (f : Edit) (ss : List Session) :
    pack (ss.map (editSession f)) = pack ss := by
  induction ss with
  | nil => rfl
  | cons x ss ih =>
    unfold pack at *
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih]
    simp only [editSession, hidden_snapshot]

private theorem edited_put (f : Edit) (who : Scope) (rs : List Receipt) (ss : List Session) :
    put who (rs.map (Persistence.changeDetails f)) (ss.map (editSession f)) =
      (put who rs ss).map (editSession f) := by
  induction ss with
  | nil => rfl
  | cons x ss ih =>
    by_cases same : x.1 = who <;>
      simp only [List.map_cons, put, show (editSession f x).1 = x.1 from rfl, same,
        ite_true, ite_false, ih, List.filter_map]
    all_goals rfl

private theorem edited_step (encode : Encode) (f : Edit) (s : Browser) (e : Event) :
    step encode (editBrowser f s) (editEvent f e) = editBrowser f (step encode s e) := by
  cases e with
  | save rs =>
    simp only [step, sessions, writes, selection, editBrowser, editEvent, edited_put, hidden_pack]
  | _ => rfl

/-- Even a reader of the raw shared key sees the same bytes under arbitrary
    substitutions of omitted receipt fields. Other public inputs are fixed. -/
theorem hidden (encode : Encode) (f : Edit) (s : Browser) (xs : List Event) :
    (run encode (editBrowser f s) (xs.map (editEvent f))).store = (run encode s xs).store := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [run, List.map_cons, List.foldl_cons, edited_step]
    exact ih _

/-! ## Successful clears and subsequent writes -/

private theorem equal_slot (a b : Store) (ws : Writes) (k : Slot) (h : a k = b k) :
    Persistence.run a ws k = Persistence.run b ws k := by
  induction ws generalizing a b with
  | nil => exact h
  | cons w ws ih =>
    apply ih
    simp [h]

def TraderEqual (s t : Browser) :=
  s.selected = t.selected ∧ s.sessions = t.sessions ∧
    ∀ k ∈ slots true, s.store k = t.store k

private theorem keep_trader (h : TraderEqual s t) (xs : List Event) :
    TraderEqual (run encode s xs) (run encode t xs) := by
  induction xs generalizing s t with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    obtain ⟨name, data, mem⟩ := h
    cases s
    cases t
    simp only at name data
    subst_vars
    refine ⟨rfl, ?_, fun k owned => ?_⟩
    · cases x <;> rfl
    · cases x <;> exact equal_slot _ _ _ k (mem k owned)

/-- No assumption on prior synchronization or equality of saved values.
    The suffix fixes future choices and writes, including subsequent clears. -/
theorem trader_cleared (encode : Encode) (s t : Browser) (next : Scope) (xs : List Event) :
    TraderEqual (run encode s (.clear next :: xs)) (run encode t (.clear next :: xs)) := by
  apply keep_trader (s := step encode s (.clear next)) (t := step encode t (.clear next)) (xs := xs)
  exact ⟨rfl, rfl, fun k owned =>
    (Persistence.trader_cleared _ k owned).trans (Persistence.trader_cleared _ k owned).symm⟩

private theorem keep_console (xs : List Event) (k : Slot) (owned : k ∈ slots false)
    (h : s.store k = t.store k) :
    (run encode s xs).store k = (run encode t xs).store k := by
  induction xs generalizing s t with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    cases x with
    | save rs =>
      simp [slots, consoleWrites] at owned
      rcases owned with rfl | rfl | rfl | rfl <;> exact h
    | _ => exact equal_slot _ _ _ k h

theorem console_cleared (encode : Encode) (s t : Browser) (a b : String → String)
    (xs : List Event) (k : Slot) (owned : k ∈ slots false) :
    (run encode s (.clearConsole a :: xs)).store k =
      (run encode t (.clearConsole b :: xs)).store k := by
  apply keep_console (s := step encode s (.clearConsole a))
    (t := step encode t (.clearConsole b)) xs k owned
  exact Persistence.console_cleared _ _ _ _ k owned

theorem separate_clears (encode : Encode) (s : Browser) (next : Scope) (prior : String → String)
    (k : Slot) :
    (k ∈ slots false → (step encode s (.clear next)).store k = s.store k) ∧
    (k ∈ slots true → (step encode s (.clearConsole prior)).store k = s.store k) := by
  constructor
  · intro owned
    simp [slots, consoleWrites] at owned
    rcases owned with rfl | rfl | rfl | rfl <;> rfl
  · intro owned
    simp [slots, traderWrites] at owned
    rcases owned with rfl | rfl | rfl | rfl <;> rfl

/-! ## Raw storage throughout two independent histories -/

/-- These inputs come from receipts before any storage operation or encoding.
    The enclosing session contributes the scope separately. -/
inductive Reminder where
  | hashed (label hash : String)
  | started (label time : String)

def visible (rs : List Receipt) : List Reminder :=
  (rs.filter fun r => !r.resolved).map fun r =>
    if r.hasHash then .hashed (r.fields "label") (r.fields "hash")
    else .started (r.fields "label") (r.fields "startedAtMs")

def visibleSession (x : Session) := (x.1, visible x.2)

private def fields (who : Scope) : Reminder → Row
  | .hashed label hash => (who.key, [("hash",hash), ("label",label)])
  | .started label time => (who.key, [("label",label), ("startedAtMs",time)])

private theorem visible_pack (ss : List Session) :
    pack ss = (ss.map visibleSession).flatMap (fun x => x.2.map (fields x.1)) := by
  unfold pack
  rw [List.flatMap_map]
  apply congrArg (fun f : Session → List Row => ss.flatMap f)
  funext x
  simp only [visibleSession, visible, snapshot, pending, List.filter_map, List.map_map]
  apply List.map_congr_left
  intro r _
  cases h : r.hasHash <;>
    simp [Privacy.stored, Privacy.Source.pendingFields, bind, h, fields, Scope.key]

private theorem visible_put {ss tt : List Session} {xs ys : List Receipt} (who : Scope)
    (prior : ss.map visibleSession = tt.map visibleSession) (same : visible xs = visible ys) :
    (put who xs ss).map visibleSession = (put who ys tt).map visibleSession := by
  have saved : visibleSession (who,xs) = visibleSession (who,ys) := by
    simp [visibleSession, same]
  induction ss generalizing tt with
  | nil =>
    cases tt with
    | nil => simp [put,saved]
    | cons => contradiction
  | cons x ss ih =>
    cases tt with
    | nil => contradiction
    | cons y tt =>
      obtain ⟨head,tail⟩ := List.cons.inj prior
      have eq : x.1 = y.1 := congrArg (fun p : Scope × List Reminder => p.1) head
      by_cases found : y.1 = who
      · have drop := congrArg (List.filter (fun v : Scope × List Reminder =>
          !decide (v.1 = who))) tail
        rw [List.filter_map, List.filter_map] at drop
        simp only [put,eq,found,ite_true,List.map_cons,saved]
        exact congrArg (List.cons _) drop
      · simp [put,eq,found,head,ih tail]

/-- Each pair of saves can vary independently. Even the incoming state
    functions of preference writes can differ on unselected expressions. -/
inductive Related : Event → Event → Prop
  | select (who : Scope) : Related (.select who) (.select who)
  | save {rs ts : List Receipt} (same : visible rs = visible ts) : Related (.save rs) (.save ts)
  | prefer (i : Fin traderWrites.length) {a b : String → String}
      (selected : a traderWrites[i].2 = b traderWrites[i].2) : Related (.prefer i a) (.prefer i b)
  | console {a b : String → String} (selected : ∀ p ∈ consoleWrites, a p.2 = b p.2) :
      Related (.console a) (.console b)
  | clear (next : Scope) : Related (.clear next) (.clear next)
  | clearConsole {a b : String → String}
      (bookmarks : a "state.local.bridgeBookmarks" = b "state.local.bridgeBookmarks")
      (lookups : a "state.local.proofLookups" = b "state.local.proofLookups") :
      Related (.clearConsole a) (.clearConsole b)

def Aligned : List Event → List Event → Prop
  | [], [] => True
  | x :: xs, y :: ys => Related x y ∧ Aligned xs ys
  | _, _ => False

structure Agree (s t : Browser) : Prop where
  selected : s.selected = t.selected
  sessions : s.sessions.map visibleSession = t.sessions.map visibleSession
  initial : s.store = t.store

private theorem paired_step {x y : Event} (prior : Agree s t) (h : Related x y) :
    writes encode s x = writes encode t y ∧ Agree (step encode s x) (step encode t y) := by
  suffices next : selection s.selected x = selection t.selected y ∧
      (sessions s x).map visibleSession = (sessions t y).map visibleSession ∧
      writes encode s x = writes encode t y by
    obtain ⟨who,rows,eq⟩ := next
    exact ⟨eq,who,rows,by simp only [step,prior.initial,eq]⟩
  cases h with
  | select => exact ⟨rfl,prior.sessions,rfl⟩
  | save same =>
    have update := visible_put t.selected prior.sessions same
    refine ⟨prior.selected, ?_, ?_⟩
    · rw [sessions, sessions, prior.selected, update]
    · rw [writes, writes, prior.selected, visible_pack, visible_pack, update]
  | prefer i selected => exact ⟨prior.selected,prior.sessions,by simp only [writes,selected]⟩
  | console selected =>
    refine ⟨prior.selected,prior.sessions, ?_⟩
    rw [writes,writes]
    apply List.map_congr_left
    intro pair mem
    rw [selected pair mem]
  | clear => exact ⟨rfl,rfl,rfl⟩
  | clearConsole bookmarks lookups =>
    exact ⟨prior.selected,prior.sessions,by
      simp [writes,consoleReset,consoleWrites,bookmarks,lookups]⟩

/-- Preserve event boundaries and exact slot/value pairs, plus every
    intermediate store, including the first pass of a console reset. -/
def observations (encode : Encode) (s : Browser) : List Event → List (Writes × List Store)
  | [] => []
  | e :: xs =>
    let ws := writes encode s e
    let states := (List.range (ws.length + 1)).map fun i => Persistence.run s.store (ws.take i)
    (ws,states) :: observations encode (step encode s e) xs

/-- Raw writes and all storage observations agree without any decoder,
    synchronized tab, or restrictions on the initial stored strings. -/
theorem raw (encode : Encode) (start : Agree s t) {xs ys : List Event} (h : Aligned xs ys) :
    observations encode s xs = observations encode t ys ∧
      ∀ i, (run encode s (xs.take i)).store = (run encode t (ys.take i)).store := by
  induction xs generalizing ys s t with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl, fun i => by simp [run,start.initial]⟩
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨eq,next⟩ := paired_step (encode := encode) start h.1
      obtain ⟨later,stores⟩ := ih next h.2
      refine ⟨?_, ?_⟩
      · simp only [observations, eq, start.initial, later]
      · intro i
        cases i with
        | zero => exact start.initial
        | succ i => exact stores i

end SoraSwap.StorageHistory
