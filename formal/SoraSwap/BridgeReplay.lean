/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeHistory

/-!
Relate the settlement rows of all the public methods to Settlement.record.
Only host ledger admission and application are left as inputs to replay.
Registration fees are not settlement calls and must be accounted for
separately on a ledger where they change a relevant balance.
-/
namespace SoraSwap.BridgePublic
open Settlement (Call Registry record permitted effect settle operation)

variable {n : Nat} {s t u : View n} {e : Event n} {es : List (Event n)}
  {r i j : Nat} {a x : Fin n} {q z : Int} {l l' : Ledger.State n}

theorem Step.unchanged (step : Step s t e) (none : e.call = Option.none) (l : Ledger.State n) :
    t.book l = s.book l := by
  suffices (∀ k, t.locked k = s.locked k) ∧ (∀ r, t.nextNonce r = s.nextNonce r) ∧
      (∀ i, (t.sent i = true) = (s.sent i = true)) ∧ (∀ i, t.consumed i = s.consumed i) by
    obtain ⟨locks,nonces,sent,messages⟩ := this
    have tickets := funext fun i => step.permanent.ticket (sent i)
    simp only [View.book,locks,nonces,tickets,messages]
  cases step <;> rename_i h
  all_goals first | exact ⟨h.reserves,h.nonces,h.transfers,h.messages⟩ | contradiction

theorem Send.recorded (h : Send s t a r i j q z) (ready : Ready s)
    (later : Permanent t u) (l l' : Ledger.State n) :
    record u.catalog (s.book l) ⟨r,i,q.toNat,.send a j⟩ l' = t.book l' := by
  have now := ready.resolve h.active.1 h.toPermanent
  have atEnd := ready.resolve h.active.1 (h.toPermanent.trans later)
  have key := atEnd.key.trans now.key.symm
  have home : u.catalog.homeDomain (u.key r) = 0 ↔ t.home (t.key r) = 0 := by
    rw [now.domain]
    exact atEnd.localKey
  have amount := h.safe.2
  simp only [record,View.book,Call.outgoing,↓reduceIte,Settlement.State.mk.injEq,true_and]
  refine ⟨?_,?_,?_,?_⟩
  · funext k
    change (if k = u.key r ∧ u.catalog.homeDomain (u.key r) = 0 then _ else _) = _
    simp only [home]
    rw [key]
    by_cases same : k = t.key r
    · subst k
      have old := ready.locked (s.key r)
      rw [h.lock,now.key]
      simp only [true_and]
      split <;> omega
    · simp [same,h.reserves k same]
  · funext route
    by_cases same : route = r
    · subst route
      have nonnegative := ready.nonce r
      simp only [↓reduceIte,h.nextNonce,h.nonce]
      omega
    simp [same,h.nonces route same]
  · funext id
    by_cases same : id = i
    · subst id
      simp [View.ticket,h.saved.1,h.saved.2,h.issuer.1,h.issuer.2,h.posted.1,h.amountSent,h.nonce]
    simp [same,h.toPermanent.ticket (h.transfers id same)]
  · simp only [h.messages]

theorem Receive.recorded (h : Receive s t a r i x q) (ready : Ready s)
    (later : Permanent t u) (l l' : Ledger.State n) :
    record u.catalog (s.book l) ⟨r,i,q.toNat,.receive a x⟩ l' = t.book l' := by
  have now := ready.resolve h.active.1 h.toPermanent
  have atEnd := ready.resolve h.active.1 (h.toPermanent.trans later)
  have key := atEnd.key.trans now.key.symm
  have home : u.catalog.homeDomain (u.key r) = 0 ↔ t.home (t.key r) = 0 := by
    rw [now.domain]
    exact atEnd.localKey
  have amount := h.safe.2
  simp only [record,View.book,Call.outgoing,Bool.false_eq_true,↓reduceIte,
    Settlement.State.mk.injEq,true_and]
  refine ⟨?_,?_,?_,?_⟩
  · funext k
    change (if k = u.key r ∧ u.catalog.homeDomain (u.key r) = 0 then _ else _) = _
    simp only [home]
    rw [key]
    by_cases same : k = t.key r
    · subst k
      rw [h.lock,now.key]
      simp only [true_and]
      split <;> omega
    · simp [same,h.reserves k same]
  · simp only [h.nonces]
  · exact funext fun i => (h.toPermanent.ticket (h.transfers i)).symm
  · funext id
    by_cases same : id = i
    · subst id
      simp [h.consumed]
    simp [same,h.messages id same]

/-- The administrative and listing calls are omitted from this projection.
    The equality uses the actual per-call controls and pre/post contract maps. -/
theorem Step.settles (step : Step s t e) (ready : Ready s) (later : Permanent t u)
    {call : Call n} (picked : e.call = some call) (auth : Ledger.Admit n) :
    settle u.catalog s.controls auth (s.book l) call = some (t.book l') ↔
    effect auth l (operation u.catalog call) = some l' := by
  have facts : permitted u.catalog s.controls (s.book l) call = true ∧
      ∀ out, record u.catalog (s.book l) call out = t.book out := by
    cases step <;> simp [Event.call] at picked <;> subst call <;> rename_i h
    all_goals exact ⟨h.permitted ready later l,h.recorded ready later l⟩
  simp only [settle,facts.1,↓reduceIte,Option.map_eq_some_iff]
  constructor
  · rintro ⟨out,ok,eq⟩
    rw [facts.2 out] at eq
    have same : out = l' := congrArg Settlement.State.ledger eq
    exact same ▸ ok
  · intro ok
    exact ⟨l',ok,facts.2 l'⟩

inductive Applied (catalog : Registry n) : Ledger.State n → List (Call n) → Ledger.State n → Prop where
  | nil {l : Ledger.State n} : Applied catalog l [] l
  | cons {l mid last : Ledger.State n} {call : Call n} {calls : List (Call n)} {auth : Ledger.Admit n}
      (accepted : effect auth l (operation catalog call) = some mid)
      (rest : Applied catalog mid calls last) : Applied catalog l (call :: calls) last

theorem Trace.replay (h : Trace s es t) (ready : Ready s) (later : Permanent t u)
    (applied : Applied u.catalog l (es.filterMap Event.call) l') :
    Settlement.Run u.catalog (s.book l) (es.filterMap Event.call) (t.book l') := by
  induction h generalizing l with
  | nil => cases applied; exact .nil _
  | @cons s mid t e es head tail ih =>
    simp only [List.filterMap_cons] at applied ⊢
    cases picked : e.call with
    | none =>
      rw [picked] at applied
      rw [← head.unchanged picked]
      exact ih (head.ready ready) later applied
    | some call =>
      rw [picked] at applied
      cases applied with
      | cons effect remaining =>
        exact .cons ((head.settles ready (tail.permanent.trans later) picked _).mpr effect)
          (ih (head.ready ready) later remaining)

theorem Init.replay {v : View n} {b g : Fin n} {c : Ledger.Asset}
    (init : Init v s a c b q x g) (h : Trace s es t)
    (applied : Applied t.catalog l (es.filterMap Event.call) l') :
    Settlement.Run t.catalog (Settlement.initial l) (es.filterMap Event.call) (t.book l') := by
  rw [← init.empty l]
  exact h.replay init.ready (Trace.nil.permanent) applied

theorem Send.ordered (h : Send s t a r i j q z) (after : Trace t es u)
    {v : View n} {i' j' : Nat} {q' z' : Int} (next : Send u v x r i' j' q' z') :
    z < z' := by
  have inc := after.nextNonce r
  rw [h.nextNonce] at inc
  rw [next.nonce]
  omega

end SoraSwap.BridgePublic
