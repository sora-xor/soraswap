/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10RollbackHost

/-! Principal queue projection. Each child sees the actual prefix.
Return to the caller through a snapshot before processing the next
window. This meter only includes principal instructions. Other host
output reservations, including retained reads, are accounted separately. -/
namespace SoraSwap.CodeC10RollbackReplay
open CodeC10RollbackCatalog (Mode permit)
open CodeC10RollbackHost (returned outcome finished finish)
open CodeC10GuestQueue (Window Settings send replay)
open CodeC10HostQueue (State Pricing change)
open CodeC10Queue (Catalog Valid)

inductive Plan where
  | done
  | issue (w : Window) (rest : Plan)
  | call (kind : Mode) (outer : Nat) (body rest : Plan)

def linear : Plan → List Window
  | .done => []
  | .issue w rest => w :: linear rest
  | .call _ _ body rest => linear body ++ linear rest

inductive Safe : Mode → Plan → Prop where
  | done {m} : Safe m .done
  | issue {m w rest} : m ≠ .view → Safe m rest → Safe m (.issue w rest)
  | call {m k tag body rest} :
      permit m k → tag ≠ 3 → (k = .view → linear body = []) →
      Safe k body → Safe m rest → Safe m (.call k tag body rest)

abbrev Answer (n : Nat) := Option (State n × List Nat)
abbrev Next (n : Nat) := State n → List (Settings n) → Answer n

variable {n : Nat}

def stop : Next n
  | s,[] => some (s,[])
  | _,_::_ => none

def pay (query : Option Catalog) (fees : Pricing n) (w : Window) (next : Next n) : Next n
  | _,[] => none
  | s,d::ds => do
    let (t,g) ← send query fees s w d
    let (u,gs) ← next t ds
    return (u,g::gs)

def flat (query : Option Catalog) (fees : Pricing n) (next : Next n) : List Window → Next n
  | [] => next
  | w::ws => pay query fees w (flat query fees next ws)

-- The receipt lane requires successful return validation, publication,
-- custody and finalization. It supplies no Result tag. Such schemas
-- cannot enter this lane without an additional checked decoder.
def resume (k : Mode) (tag len : Nat) (next : Next n) : Next n :=
  fun t ds => do
    let how := outcome k (returned tag none) true
    guard (finished how true)
    next {t with queued := finish how len t.queued} ds

def execute (query : Option Catalog) (fees : Pricing n) : Plan → Mode → Next n → Next n
  | .done,_,next => next
  | .issue w rest,m,next => fun s ds => do
    guard (m ≠ .view)
    pay query fees w (execute query fees rest m next) s ds
  | .call k tag body rest,m,next => fun s ds => do
    guard (permit m k)
    let after := execute query fees rest m next
    execute query fees body k (resume k tag s.queued.items.length after) s ds

def run (query : Option Catalog) (fees : Pricing n) (s : State n) (m : Mode)
    (p : Plan) (ds : List (Settings n)) :=
  execute query fees p m stop s ds

variable {query : Option Catalog} {fees : Pricing n} {w : Window} {d : Settings n}
  {s t : State n} {g : Nat} {m : Mode} {p : Plan}

theorem validAfter (valid : Valid change s.queued) (ok : send query fees s w d = some (t,g)) :
    Valid change t.queued := by
  simp only [send,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,put⟩ := ok
  exact (CodeC10HostQueue.appended put valid).1

theorem concat (query : Option Catalog) (fees : Pricing n) (next : Next n) (ws vs : List Window) :
    flat query fees next (ws ++ vs) = flat query fees (flat query fees next vs) ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.cons_append,flat,ih]

theorem replayed (query : Option Catalog) (fees : Pricing n) (s : State n)
    (ws : List Window) (ds : List (Settings n)) :
    flat query fees stop ws s ds = replay query fees s ws ds := by
  induction ws generalizing s ds with
  | nil => cases ds <;> rfl
  | cons w ws ih =>
    cases ds with
    | nil => rfl
    | cons d ds => simp only [flat,pay,replay,ih]

theorem liftPay {a b : Next n}
    (agrees : ∀ t, Valid change t.queued → ∀ ds, a t ds = b t ds)
    (valid : Valid change s.queued) (ds : List (Settings n)) :
    pay query fees w a s ds = pay query fees w b s ds := by
  cases ds with
  | nil => rfl
  | cons d ds =>
    cases hit : send query fees s w d with
    | none => simp [pay,hit]
    | some pair =>
      obtain ⟨t,g⟩ := pair
      simp [pay,hit,agrees _ (validAfter valid hit)]

theorem liftFlat {a b : Next n}
    (agrees : ∀ t, Valid change t.queued → ∀ ds, a t ds = b t ds)
    (ws : List Window) (valid : Valid change s.queued) (ds : List (Settings n)) :
    flat query fees a ws s ds = flat query fees b ws s ds := by
  induction ws generalizing s ds with
  | nil => exact agrees s valid ds
  | cons w ws ih => exact liftPay (fun _ => ih) valid ds

theorem same (safe : Safe m p) (next : Next n) (valid : Valid change s.queued)
    (ds : List (Settings n)) :
    execute query fees p m next s ds = flat query fees next (linear p) s ds := by
  induction safe generalizing s ds next with
  | done => rfl
  | issue permission _ ih =>
    simp only [execute,guard,ite_eq_left permission,pure,bind,Option.bind_some,linear,flat]
    exact liftPay (fun _ => ih next) valid ds
  | @call m k tag body rest allowed plain idle _ _ sub tail =>
    simp only [execute,linear,guard,allowed,↓reduceIte,pure,bind,Option.bind_some,
      sub _ valid,concat]
    have good : returned tag none = some false := ite_eq_left plain
    by_cases isView : k = .view
    · rw [idle isView,flat,flat]
      simp only [resume,good,CodeC10RollbackHost.unchanged valid]
      subst k
      exact tail next valid ds
    · apply liftFlat _ _ valid
      intro t valid' more
      have write : outcome k (some false) true = .commit := by
        simp [CodeC10RollbackHost.published,isView]
      simp only [resume,good,write]
      exact tail next valid' more

/-- Equality also covers failures, missing settings, and trailing
settings. There is no hypothesis that the flat queue accepted. -/
theorem equivalent (safe : Safe m p) (valid : Valid change s.queued)
    (ds : List (Settings n)) :
    run query fees s m p ds = replay query fees s (linear p) ds := by
  rw [run,same safe _ valid,replayed]

end SoraSwap.CodeC10RollbackReplay
