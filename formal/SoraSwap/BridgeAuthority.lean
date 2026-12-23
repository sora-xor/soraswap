/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeHistory

/-!
Authority and pauses for successful calls on one bridge. Both the key
used to lift a pause and any settlement route are resolved against the
closing registry. Its permanent records include aliases registered
during the trace. The caller identity is assumed authenticated.
-/
namespace SoraSwap.BridgePublic

variable {n : Nat} {s t u v : View n} {e : Event n} {es : List (Event n)}
  {r k i j : Nat} {a b x : Fin n} {q z : Int} {c : Ledger.Asset}

theorem Rotate.by_owner (h : Rotate s t a b) : a = s.owner :=
  h.authority.1.trans h.constants.1.1.1.1

theorem Lift.by_owner (h : Lift s t a k) : a = s.owner :=
  h.operator.trans h.constants.1.1.1.1

theorem Freeze.authorized (h : Freeze s t a k) : a = s.owner ∨ a = s.guardian := by
  rw [← h.constants.1.1.1.1, ← h.constants.1.1.1.2]
  exact h.operator

/-- The authority at the end is either unchanged or the owner named it
    in a rotation on this trace. -/
theorem Trace.authority (trace : Trace s es t) :
    t.proof = s.proof ∨ Event.rotate s.owner t.proof ∈ es := by
  induction trace with
  | nil => exact .inl rfl
  | @cons s mid t e es step _ ih =>
    rcases ih with same | rotated
    · rw [same]
      cases step <;> rename_i h
      all_goals try exact .inl h.authority
      exact .inr (List.mem_cons.mpr (.inl (by rw [← h.by_owner,h.authority.2])))
    · rw [← step.permanent.constants.1.1.1.1]
      exact .inr (List.mem_cons_of_mem _ rotated)

def Event.updateProof (owner current : Fin n) : Event n → Fin n
  | .rotate actor proof => if actor = owner then proof else current
  | _ => current

theorem Trace.current_authority (trace : Trace s es t) :
    t.proof = es.foldl (Event.updateProof s.owner) s.proof := by
  induction trace with
  | nil => rfl
  | @cons s mid t e es step _ ih =>
    have here : mid.proof = Event.updateProof s.owner s.proof e := by
      cases step <;> rename_i h
      all_goals try exact h.authority
      simp [Event.updateProof,h.by_owner,h.authority.2]
    rw [ih,step.permanent.constants.1.1.1.1,here]
    rfl

/-- A successful receipt uses the last owner designation, or the opening
    proof authority if no rotation occurred. -/
theorem Receive.authority_origin (prior : Trace s es t) (h : Receive t u a r i x q) :
    a = es.foldl (Event.updateProof s.owner) s.proof ∧
    (a = s.proof ∨ Event.rotate s.owner a ∈ es) := by
  rw [h.authorized]
  exact ⟨prior.current_authority,prior.authority⟩

/-- A lift through any registered alias of the same ledger asset counts. -/
def View.lifted (u : View n) (c : Ledger.Asset) (es : List (Event n)) : Prop :=
  ∃ k, u.hasAsset k = true ∧ u.asset k = c ∧ Event.lift u.owner k ∈ es

theorem Step.frozen (step : Step s t e) (later : Permanent t u) (flag : s.paused c = 1)
    (blocked : ¬ u.lifted c (e :: es)) : t.paused c = 1 := by
  cases step <;> rename_i h
  all_goals try exact (h.pauses c).trans flag
  case freeze a k =>
    by_cases same : c = t.asset k
    · rw [same]
      exact h.flag
    exact (h.pauses c same).trans flag
  case lift a k =>
    by_cases same : c = t.asset k
    · obtain ⟨⟨⟨listed,alias⟩,_⟩,_⟩ := later.listed k h.entry
      exact False.elim (blocked ⟨k,listed,alias.trans same.symm,
        List.mem_cons.mpr (.inl (by rw [h.operator,later.constants.1.1.1.1]))⟩)
    exact (h.pauses c same).trans flag

theorem Step.unpaused (step : Step s t e) (ready : Ready s) (later : Permanent t u)
    {call : Settlement.Call n} (picked : e.call = some call) :
    s.paused (u.asset (u.key call.route)) = 0 := by
  cases step <;> simp [Event.call] at picked <;> subst call <;> rename_i h
  all_goals
    have resolved := ready.resolve h.active.1 (h.toPermanent.trans later)
    exact (congrArg s.paused resolved.asset).trans h.safe.1

/-- Excludes both settlement directions throughout a frozen interval,
    including newly activated routes. -/
theorem Trace.frozen (trace : Trace s es t) (ready : Ready s) (flag : s.paused c = 1)
    (blocked : ¬ t.lifted c es) :
    t.paused c = 1 ∧ ∀ call ∈ es.filterMap Event.call, t.asset (t.key call.route) ≠ c := by
  induction trace with
  | nil => exact ⟨flag, by simp⟩
  | @cons s mid t e es step tail ih =>
    have next := step.frozen tail.permanent flag blocked
    have noLift : ¬ t.lifted c es := by
      rintro ⟨key,listed,alias,lifted⟩
      exact blocked ⟨key,listed,alias,List.mem_cons_of_mem _ lifted⟩
    obtain ⟨last,rest⟩ := ih (step.ready ready) next noLift
    refine ⟨last,?_⟩
    intro call member
    obtain ⟨evt,occurs,picked⟩ := List.mem_filterMap.mp member
    rcases List.mem_cons.mp occurs with rfl | later
    · have free := step.unpaused ready tail.permanent picked
      intro same
      rw [same,flag] at free
      contradiction
    exact rest call (List.mem_filterMap.mpr ⟨evt,later,picked⟩)

theorem Freeze.persistent (h : Freeze s t a k) (ready : Ready s) (after : Trace t es u)
    (blocked : ¬ u.lifted (u.asset k) es) :
    u.paused (u.asset k) = 1 ∧
    ∀ call ∈ es.filterMap Event.call, u.asset (u.key call.route) ≠ u.asset k := by
  have alias := (after.permanent.listed k h.entry).1.1.2
  exact after.frozen ((Step.freeze h).ready ready) (by rw [alias]; exact h.flag) blocked

theorem Freeze.blocked (h : Freeze s t a k) (ready : Ready s) (after : Trace t es u)
    (blocked : ¬ u.lifted (u.asset k) es) (alias : u.asset (u.key r) = u.asset k) :
    (¬ Send u v b r i j q z) ∧ (¬ Receive u v b r i x q) := by
  have paused := (h.persistent ready after blocked).1
  have current := after.ready ((Step.freeze h).ready ready)
  constructor <;> intro pay
  all_goals
    have free := pay.safe.1
    rw [(current.linked _ pay.active.1).coin,alias,paused] at free
    contradiction

end SoraSwap.BridgePublic
