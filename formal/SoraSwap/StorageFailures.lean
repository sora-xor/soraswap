/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ConsoleStorage

/-!
Model individual failed writes and removals. The UI catches the error
and continues. Each failure leaves that slot unchanged. The writer policy
can inspect the attempted slot and serialized value, prior outcomes and
storage contents. It cannot inspect the original request or receipt.
The supplied schedule fixes the actions and other in-memory updates.
-/
namespace SoraSwap.StorageFailures
open Persistence (Slot Store)
open StorageHistory (Browser Event Encode Writes)
abbrev Write := Slot × Option String

structure Attempt where
  operation : Write
  accepted : Bool
  after : Store

structure Observation where
  store : Store
  log : List Attempt

abbrev Policy := Observation → Write → Bool

def issue (policy : Policy) (s : Observation) (op : Write) : Observation :=
  let ok := policy s op
  let next := if ok then Persistence.run s.store [op] else s.store
  ⟨next,s.log ++ [⟨op,ok,next⟩]⟩

def execute (policy : Policy) (encode : Encode) (s : Browser) (prior : List Attempt) :
    List Event → Observation
  | [] => ⟨s.store,prior⟩
  | e :: es =>
    let done := (StorageHistory.writes encode s e).foldl (issue policy) ⟨s.store,prior⟩
    let next := StorageHistory.step encode s e
    execute policy encode {next with store := done.store} done.log es

def plan (encode : Encode) (s : Browser) (es : List Event) : Writes :=
  ((StorageHistory.observations encode s es).map Prod.fst).flatten

variable (encode : Encode) (policy : Policy)

theorem plan_cons (s : Browser) (e : Event) (es : List Event) :
    plan encode s (e :: es) =
      StorageHistory.writes encode s e ++ plan encode (StorageHistory.step encode s e) es := by
  simp [plan,StorageHistory.observations]

/-- Until a reload, the in-memory projection selects the next writes.
    Past failures can affect the writer without changing that projection. -/
theorem independent (s : Browser) (other : Store) (es : List Event) :
    plan encode {s with store := other} es = plan encode s es := by
  induction es generalizing s other with
  | nil => rfl
  | cons e es ih =>
    rw [plan_cons,plan_cons]
    have same : StorageHistory.writes encode {s with store := other} e =
        StorageHistory.writes encode s e := by cases e <;> rfl
    have next : StorageHistory.step encode {s with store := other} e =
        {StorageHistory.step encode s e with
          store := Persistence.run other (StorageHistory.writes encode s e)} := by
      cases e <;> rfl
    rw [same,next,ih]

theorem replay (s : Browser) (prior : List Attempt) (es : List Event) :
    execute policy encode s prior es =
      (plan encode s es).foldl (issue policy) ⟨s.store,prior⟩ := by
  induction es generalizing s prior with
  | nil => rfl
  | cons e es ih =>
    simp only [execute,ih,independent,plan_cons,List.foldl_append]

def successful (log : List Attempt) : Writes :=
  log.filterMap fun a => if a.accepted then some a.operation else none

private theorem applied (ops : Writes) (start : Store) (s : Observation)
    (prior : s.store = Persistence.run start (successful s.log)) :
    let out := ops.foldl (issue policy) s
    out.log.map Attempt.operation = s.log.map Attempt.operation ++ ops ∧
    out.store = Persistence.run start (successful out.log) := by
  induction ops generalizing s with
  | nil => exact ⟨by simp,prior⟩
  | cons op ops ih =>
    have consistent : (issue policy s op).store =
        Persistence.run start (successful (issue policy s op).log) := by
      cases ok : policy s op <;>
        simp [issue,successful,ok,Persistence.run,List.foldl_append] at prior ⊢ <;> rw [prior]
    obtain ⟨order,stored⟩ := ih _ consistent
    exact ⟨by simpa [issue] using order,stored⟩

theorem audit (s : Browser) (es : List Event) :
    let out := execute policy encode s [] es
    out.log.map Attempt.operation = plan encode s es ∧
    out.store = Persistence.run s.store (successful out.log) := by
  rw [replay]
  exact applied policy _ _ _ rfl

/-- Any retained value comes from the last successful write to that
    slot. A failure later in the sequence does not undo it. -/
theorem last_write (s : Browser) (es : List Event) (before after : Writes)
    (slot : Slot) (value : Option String)
    (written : successful (execute policy encode s [] es).log = before ++ (slot,value) :: after)
    (last : slot ∉ after.map Prod.fst) :
    (execute policy encode s [] es).store slot = value := by
  rw [(audit encode policy s es).2,written]
  unfold Persistence.run
  rw [List.foldl_append,List.foldl_cons]
  exact (Persistence.unrelated _ _ _ last).trans (by simp)

theorem retained (s : Browser) (es : List Event) (slot : Slot)
    (miss : slot ∉ (successful (execute policy encode s [] es).log).map Prod.fst) :
    (execute policy encode s [] es).store slot = s.store slot := by
  rw [(audit encode policy s es).2]
  exact Persistence.unrelated _ _ _ miss

/-- Compare attempted operations, individual success bits, all intermediate
    stores and the final contents. Both sides use the same policy, which
    may base each decision on the full preceding observation. -/
theorem identical (lower : String → String) (console : ConsoleStorage.Serialize)
    {s t : Browser} {xs ys : List ConsoleStorage.Action} (start : StorageHistory.Agree s t)
    (same : ConsoleStorage.Aligned lower xs ys) :
    execute policy encode s [] (xs.map (ConsoleStorage.event lower console)) =
      execute policy encode t [] (ys.map (ConsoleStorage.event lower console)) := by
  have raw := (ConsoleStorage.raw lower console encode start same).1
  rw [replay,replay,start.initial]
  unfold plan
  rw [raw]

def allow : Policy := fun _ _ => true

private theorem complete (s : Observation) (ops : Writes) :
    (ops.foldl (issue allow) s).store = Persistence.run s.store ops := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih => exact ih (issue allow s op)

theorem uninterrupted (s : Browser) (prior : List Attempt) (es : List Event) :
    (execute allow encode s prior es).store = (StorageHistory.run encode s es).store := by
  rw [replay,complete]
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [plan_cons]
    simp only [Persistence.run,List.foldl_append]
    exact ih (StorageHistory.step encode s e)

/-- A successful retry removes all four trader slots, even after earlier
    failures. It does not erase past observations. -/
theorem retry_trader (s : Browser) (prior : List Attempt) (next : StorageHistory.Scope)
    (slot : Slot) (owned : slot ∈ Persistence.slots true) :
    (execute allow encode s prior [.clear next]).store slot = none := by
  rw [uninterrupted]
  exact Persistence.trader_cleared s.store slot owned

theorem retry_console (s t : Browser) (left right : List Attempt) (a b : String → String)
    (slot : Slot) (owned : slot ∈ Persistence.slots false) :
    (execute allow encode s left [.clearConsole a]).store slot =
      (execute allow encode t right [.clearConsole b]).store slot := by
  rw [uninterrupted,uninterrupted]
  exact Persistence.console_cleared _ _ _ _ _ owned

end SoraSwap.StorageFailures
