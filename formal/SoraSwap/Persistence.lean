import SoraSwap.Privacy

/-!
Browser persistence. Assumes ordinary JSON, stable enumeration order, faithful
key normalization and successful storage operations. Inputs under public names
are observable, including account IDs, bridge IDs and status diagnostics.
-/

namespace SoraSwap.Persistence

open Privacy Privacy.Source

theorem storage_plan :
    consoleWrites = [
      ("soraswap.contractConsole.recentRequests.v1", "state.local.recentRequests"),
      ("soraswap.contractConsole.transactionStatuses.v1", "state.local.transactionStatuses"),
      ("soraswap.contractConsole.bridgeBookmarks.v1", "state.local.bridgeBookmarks"),
      ("soraswap.contractConsole.proofLookups.v1", "state.local.proofLookups")] ∧
    traderWrites = [
      ("soraswap.trader.selectedEnvironment.v1", "state.local.selectedEnvironment"),
      ("soraswap.trader.authorityByEnvironment.v1", "state.local.authorityByEnvironment"),
      ("soraswap.trader.liveModeEnabled.v1", "state.liveModeEnabled")] ∧
    sessionKey = "soraswap.trader.pendingTrades.v1" ∧
    previewDepth = 2 ∧ previewItems = 4 ∧ previewFields = 8 ∧ historyKeys = 12 := by
  decide

/-! ## Console history -/

/-- Preserve raw key spelling and order. Leaves encode scalar values after
    string truncation, whose JavaScript implementation is trusted. -/
inductive Value where
  | leaf (encoded : String)
  | array (items : List Value)
  | object (rows : List (String × Value))

variable (normalize : String → String)

def visible (pair : String × Value) : Bool :=
  !consoleKeys.contains (normalize pair.1)

def preview : Nat → Value → Value
  | _, .leaf s => .leaf s
  | 0, .array xs => .leaf s!"[{xs.length} item(s)]"
  | 0, .object _ => .leaf "{...}"
  | n + 1, .array xs => .array ((xs.take previewItems).map (preview n))
  | n + 1, .object rows =>
    .object (((rows.filter (visible normalize)).take previewFields).map
      fun row => (row.1, preview n row.2))

def bounded : Nat → Value → Prop
  | _, .leaf _ => True
  | 0, _ => False
  | n + 1, .array xs => xs.length ≤ previewItems ∧ ∀ x ∈ xs, bounded n x
  | n + 1, .object rows =>
    rows.length ≤ previewFields ∧ ∀ r ∈ rows, normalize r.1 ∉ requestKeys ∧ bounded n r.2

/-- The extracted limits apply at every emitted container. Even a credential
    containing a nested object leaves no classified field in this projection. -/
theorem preview_bounded (n : Nat) (v : Value) :
    bounded normalize n (preview normalize n v) := by
  induction n generalizing v with
  | zero => cases v <;> simp [preview, bounded]
  | succ n ih =>
    cases v with
    | leaf => trivial
    | array xs =>
      simp only [preview, bounded, List.length_map, List.length_take]
      refine ⟨Nat.min_le_left _ _, ?_⟩
      intro x h
      obtain ⟨item, _, rfl⟩ := List.mem_map.mp h
      exact ih item
    | object rows =>
      simp only [preview, bounded, List.length_map, List.length_take]
      refine ⟨Nat.min_le_left _ _, ?_⟩
      intro r h
      obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp h
      have vis := (List.mem_filter.mp (List.mem_of_mem_take hp)).2
      exact ⟨by simpa [visible, key_policy.2.1] using vis, ih _⟩

/-- Replace entire credential subtrees at any traversed depth. Array shape and
    ordinary names remain fixed. Use any fuel, including the full tree depth. -/
def edit (replace : String → Value → Value) : Nat → Value → Value
  | 0, v => v
  | _ + 1, .leaf s => .leaf s
  | fuel + 1, .array xs => .array (xs.map (edit replace fuel))
  | fuel + 1, .object rows => .object (rows.map fun r =>
    (r.1, if normalize r.1 ∈ requestKeys then replace r.1 r.2 else edit replace fuel r.2))

theorem preview_noninterference (replace : String → Value → Value) (fuel n : Nat) (v : Value) :
    preview normalize n (edit normalize replace fuel v) = preview normalize n v := by
  induction fuel generalizing v n with
  | zero => rfl
  | succ fuel ih =>
    cases n with
    | zero => cases v <;> simp [preview, edit]
    | succ n =>
      cases v with
      | leaf => rfl
      | array => simp [preview, edit, Function.comp_def, ih]
      | object rows =>
        simp only [preview, edit, List.filter_map, List.map_take, List.map_map,
          Function.comp_def, visible, Value.object.injEq]
        apply congrArg (List.take previewFields)
        apply List.map_congr_left
        intro pair hp
        have vis := (List.mem_filter.mp hp).2
        have clean : normalize pair.1 ∉ requestKeys := by simpa [key_policy.2.1] using vis
        simp [clean, ih]

/-- Authority, gas and the four bookmark inputs are separate public outputs.
    This models the other two fields of the saved request metadata. -/
def history (rows : List (String × Value)) :=
  (((rows.map Prod.fst).filter fun k => !consoleKeys.contains (normalize k)).take historyKeys,
   preview normalize previewDepth (.object rows))

theorem history_noninterference (replace : String → Value → Value) (fuel : Nat)
    (rows edited : List (String × Value))
    (change : edit normalize replace fuel (.object rows) = .object edited) :
    history normalize edited = history normalize rows := by
  unfold history
  refine Prod.ext ?_ ?_
  · cases fuel <;> simp [edit] at change <;> subst edited <;> simp [Function.comp_def]
  · rw [← change, preview_noninterference]

/-! ## Trader tab and preferences -/

/-- An arbitrary replacement for every unselected receipt field leaves the
    entire unresolved list unchanged, including whether the tab key is removed. -/
def changeDetails (f : Receipt → String → String) (r : Receipt) : Receipt :=
  { r with fields := fun key =>
      if key = "label" ∨ key = (if r.hasHash then "hash" else "startedAtMs")
      then r.fields key else f r key }

theorem tab_noninterference (rs : List Receipt) (f : Receipt → String → String) :
    pending (rs.map (changeDetails f)) = pending rs := by
  unfold pending
  rw [List.filter_map, List.map_map]
  apply List.map_congr_left
  intro r _
  change stored (changeDetails f r) = stored r
  apply (pending_projection _ _).mpr
  cases h : r.hasHash <;> simp [changeDetails, h]

/-- Each trader preference write is optional. Its key and value depend only on
    the selected expression. The value is modeled after JSON serialization. -/
def preferences (state : String → String) :=
  traderWrites.map fun p => (p.1, state p.2)

theorem preferences_noninterference (a b : String → String)
    (environment : a "state.local.selectedEnvironment" = b "state.local.selectedEnvironment")
    (accounts : a "state.local.authorityByEnvironment" = b "state.local.authorityByEnvironment")
    (live : a "state.liveModeEnabled" = b "state.liveModeEnabled") :
    preferences a = preferences b := by
  simp [preferences, traderWrites, environment, accounts, live]

/-! ## Successful clear operations -/

inductive Slot where
  | persistent (name : String)
  | tab (name : String)
  deriving DecidableEq

abbrev Store := Slot → Option String

/-- Unavailable storage, partial writes and concurrent changes are excluded.
    A successful remove returns absence. The console instead overwrites its
    four keys with the JSON of the corresponding empty collections. -/
def run (initial : Store) (writes : List (Slot × Option String)) : Store :=
  writes.foldl (fun state w => fun key => if key = w.1 then w.2 else state key) initial

def consoleReset (prior : String → String) : List (Slot × Option String) :=
  let writes : Bool → List (Slot × Option String) := fun emptyBookmarks => consoleWrites.map fun pair =>
    (Slot.persistent pair.1, some (match pair.2 with
      | "state.local.recentRequests" => "[]"
      | "state.local.transactionStatuses" => "{}"
      | "state.local.proofLookups" => if emptyBookmarks then "[]" else prior pair.2
      | "state.local.bridgeBookmarks" =>
        if emptyBookmarks then
          "{\"assetKeys\":[],\"routes\":[],\"transfers\":[],\"messageIds\":[]}"
        else prior pair.2
      | _ => prior pair.2))
  writes false ++ writes true

def traderReset : List (Slot × Option String) :=
  (Slot.tab sessionKey, none) :: traderWrites.map fun p => (.persistent p.1, none)

def slots (trader : Bool) : List Slot :=
  if trader then .tab sessionKey :: traderWrites.map fun p => .persistent p.1
  else consoleWrites.map fun p => .persistent p.1

theorem unrelated (s : Store) (ws : List (Slot × Option String)) (key : Slot)
    (other : key ∉ ws.map Prod.fst) : run s ws key = s key := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at other
    rw [show run s (w :: ws) = run (fun k => if k = w.1 then w.2 else s k) ws from rfl,
      ih _ other.2, ite_eq_right other.1]

/-- Clearing the console first writes a partially cleared snapshot. Once
    both passes have succeeded, no prior value remains at any of its keys. -/
theorem console_cleared (s t : Store) (a b : String → String) (k : Slot)
    (owned : k ∈ slots false) :
    run s (consoleReset a) k = run t (consoleReset b) k := by
  simp [slots, consoleWrites] at owned
  rcases owned with rfl | rfl | rfl | rfl <;> rfl

theorem trader_cleared (s : Store) (k : Slot) (owned : k ∈ slots true) :
    run s traderReset k = none := by
  simp [slots, traderWrites] at owned
  rcases owned with rfl | rfl | rfl | rfl <;> rfl

end SoraSwap.Persistence
