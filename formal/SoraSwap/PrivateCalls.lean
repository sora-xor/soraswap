/- SPDX-License-Identifier: Apache-2.0 -/
import Std

/-! Factoring out a deterministic, read-only private helper.
    A key includes the callable identity, snapshot and ordered arguments.
    A successful response supplies all output fields. An ordinary terminal
    result includes the complete public effect trace and returned state.
    Proof of correspondence for the frames and each instance is separate. -/
namespace SoraSwap.PrivateCalls

inductive Plan (K V E R : Type) where
  | done (result : R)
  | stop (error : E)
  | call (key : K) (resume : V → Plan K V E R)

inductive Failure (K E : Type) where
  | direct (e : E)
  | child (key : K)

variable {K V E R : Type}

def execute (callee : K → Except E V) : Plan K V E R → Except E R
  | .done r => .ok r
  | .stop e => .error e
  | .call k next =>
    match callee k with
    | .error e => .error e
    | .ok v => execute callee (next v)

def symbolic (accept : K → Bool) (result : K → V) :
    Plan K V E R → Except (Failure K E) R
  | .done r => .ok r
  | .stop e => .error (.direct e)
  | .call k next =>
    if accept k then symbolic accept result (next (result k)) else .error (.child k)

/-- An inconsistent success for a key reported as failed has no resolution. -/
def resolve (callee : K → Except E V) : Except (Failure K E) R → Option (Except E R)
  | .ok r => some (.ok r)
  | .error (.direct e) => some (.error e)
  | .error (.child k) =>
    match callee k with
    | .error e => some (.error e)
    | .ok _ => none

def accepts (callee : K → Except E V) (key : K) :=
  match callee key with
  | .ok _ => true
  | .error _ => false

def outputs (callee : K → Except E V) (unused : V) (key : K) :=
  match callee key with
  | .ok v => v
  | .error _ => unused

theorem reconstruct (callee : K → Except E V) (unused : V) (p : Plan K V E R) :
    resolve callee (symbolic (accepts callee) (outputs callee unused) p) =
      some (execute callee p) := by
  induction p with
  | done | stop => rfl
  | call k next ih =>
    rw [symbolic,execute]
    cases h : callee k with
    | error e => simp [accepts,h,resolve]
    | ok v =>
      simp only [accepts,h,ite_true,outputs]
      exact ih v

/-- The caller comparison covers every interpretation, including all
    combinations of successful and failed invocations on the same path. -/
def Compared (p q : Plan K V E R) :=
  ∀ accept result, symbolic accept result p = symbolic accept result q

theorem compose {p q : Plan K V E R} {source compiled : K → Except E V}
    (empty : V) (helper : ∀ k, source k = compiled k) (parent : Compared p q) :
    execute source p = execute compiled q := by
  have same := funext helper
  subst compiled
  apply Option.some.inj
  rw [← reconstruct source empty p, ← reconstruct source empty q, parent]

/-- Erasing a failed call's identity confuses distinct nominal errors
    even for a single read-only helper with no successful input. -/
theorem error_control :
    ∃ (callee : Bool → Except Nat Unit) (p q : Plan Bool Unit Nat Unit),
      (symbolic (accepts callee) (fun _ => ()) p).toOption =
        (symbolic (accepts callee) (fun _ => ()) q).toOption ∧
      execute callee p ≠ execute callee q ∧ ¬ Compared p q := by
  refine ⟨fun b => if b then .error 7 else .error 8,
    .call true .done, .call false .done, rfl, ?_, ?_⟩
  · simp [execute]
  · intro same
    have h := same (fun _ => false) (fun _ => ())
    simp [symbolic] at h

end SoraSwap.PrivateCalls
