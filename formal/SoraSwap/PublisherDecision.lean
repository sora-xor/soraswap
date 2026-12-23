/- SPDX-License-Identifier: Apache-2.0 -/
import Std

/-! The observable publisher branch after command execution. Output means
permission to pass the two captured streams to the next consumer (redaction
or the internal raw stdout path). A command error may still have diagnostics.
Advancement is permission to continue with a successful command and, for a
binding, also requires a valid response object. -/
namespace SoraSwap.PublisherDecision

inductive Outcome where
  | first
  | recovered
  | unconfirmed

def classify (first retry : Bool) : Outcome :=
  if first then .first else if retry then .recovered else .unconfirmed

def accepted : Outcome → Bool
  | .first => true
  | _ => false

def attempts : Outcome → Nat
  | .first => 1
  | _ => 2

inductive Route where
  | raw
  | submit
  | binding
  | anonymous

def hasCredential : Route → Bool
  | .submit | .binding => true
  | _ => false

def binding : Route → Bool
  | .binding | .anonymous => true
  | _ => false

structure Decision where
  diagnostics : Nat
  credentials : Nat
  output : Bool
  advance : Bool

def evaluate (r : Route) (command read scan : Bool) (stderr secret : Outcome) : Decision :=
  let clean := !hasCredential r || accepted secret
  let checked := read && accepted stderr && scan
  ⟨attempts stderr, if hasCredential r then attempts secret else 0,
    checked && (!binding r || clean), checked && command && clean⟩

variable {f g c b s : Bool} {d k : Outcome} {r : Route}

theorem first_only : accepted (classify f g) = f := by
  cases f <;> cases g <;> rfl

theorem count : attempts (classify f g) = if f then 1 else 2 := by
  cases f <;> cases g <;> rfl

theorem acknowledged : accepted d = true ↔ d = .first := by
  cases d <;> simp [accepted]

theorem allowed : (evaluate r c b s d k).output = true ↔
    b = true ∧ d = .first ∧ s = true ∧ (r = .binding → k = .first) := by
  cases r <;> simp [evaluate,hasCredential,binding,acknowledged,and_assoc]

theorem advance_iff : (evaluate r c b s d k).advance = true ↔
    b = true ∧ d = .first ∧ s = true ∧ c = true ∧ (hasCredential r = true → k = .first) := by
  cases r <;> simp [evaluate,hasCredential,acknowledged,and_assoc]

theorem incomplete (bad : b = false ∨ d ≠ .first ∨ s = false) :
    (evaluate r c b s d k).output = false ∧ (evaluate r c b s d k).advance = false := by
  simp only [← Bool.not_eq_true,allowed,advance_iff]
  grind

theorem failed_secret (bad : k ≠ .first) :
    (evaluate .binding c b s d k).output = false ∧
    (evaluate .binding c b s d k).advance = false ∧
    (evaluate .submit c b s d k).advance = false := by
  simp [evaluate,binding,hasCredential,show accepted k = false by
    simpa only [← Bool.not_eq_true,acknowledged] using bad]

/-- A guarded submit diagnostic may already have been printed at key cleanup. -/
theorem submit_order : (evaluate .submit c b s d k).output = (b && accepted d && s) := by
  simp [evaluate,binding]

theorem optional : (evaluate .anonymous c b s d k).credentials = 0 ∧
    (evaluate .anonymous c b s d k).output = (b && accepted d && s) ∧
    (evaluate .anonymous c b s d k).advance = (b && accepted d && s && c) := by
  simp [evaluate,binding,hasCredential]

end SoraSwap.PublisherDecision
