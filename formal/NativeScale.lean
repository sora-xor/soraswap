/- SPDX-License-Identifier: Apache-2.0 -/
import Lean
import Iroha.Core.Events
import SoraSwap.ScaleHistory
import NativeQuantities

/-!
Realize the application's accepted principal instructions with Iroha's
ledger events. The same resolved asset and balance keys must be used
throughout. Host policy, fees, admission side effects and triggers are
outside this principal projection. Definition creation here uses the
registry's define event. Issuance policy remains an application guard.
-/

namespace SoraSwap.NativeScale
open Ledger LedgerScale
open Iroha (AssetDefId AssetKey NumericSpec LedgerEvent)

/-- Distinct assets have distinct native definitions. Each balance index
    denotes a distinct account and scope pair within its definition. -/
structure Layout (n : Nat) where
  id : Asset → AssetDefId
  key : Asset → Fin n → AssetKey
  spec : Asset → NumericSpec
  definition : ∀ a i, (key a i).definition = id a
  distinct : ∀ {a b}, id a = id b → a = b
  separated : ∀ {a i j}, key a i = key a j → i = j

variable {n : Nat} {m : Layout n} {l v : Iroha.Ledger}
  {s t : State n} {auth : Admit n} {o : Op n} {ops : List (Op n)}

def Layout.scale (m : Layout n) (a : Asset) := (m.spec a).scale.getD 28

@[simp] theorem Layout.sameId (m : Layout n) (a b : Asset) :
    m.id a = m.id b ↔ a = b := ⟨m.distinct, fun h => h ▸ rfl⟩

@[simp] theorem Layout.sameKey (m : Layout n) (a b : Asset) (i j : Fin n) :
    m.key a i = m.key b j ↔ a = b ∧ i = j := by
  constructor
  · intro same
    have eq := m.distinct ((m.definition a i).symm.trans
      ((congrArg AssetKey.definition same).trans (m.definition b j)))
    subst b
    exact ⟨rfl, m.separated same⟩
  · rintro ⟨rfl, rfl⟩
    rfl

def Layout.visible (m : Layout n) (a : Asset) (policy : Policy) :=
  if policy = .absent then none else some (m.spec a)

structure Matches (m : Layout n) (s : State n) (l : Iroha.Ledger) : Prop where
  spec : ∀ a, l.spec (m.id a) = m.visible a (s.policy a)
  supply : ∀ a, l.supply (m.id a) = s.supply a
  balances : ∀ a i, l.amount (m.key a i) = s.balance a i

def Layout.event (m : Layout n) (o : Op n) : LedgerEvent :=
  match o.action with
  | .registerOnce => .define (m.id o.asset) (m.spec o.asset)
  | .transfer i j q => .move (m.key o.asset i) (m.key o.asset j) q
  | .mint j q => .mint (m.key o.asset j) q
  | .burn i q => .burn (m.key o.asset i) q

/-- Only recipients of actual credits need existing destination accounts. -/
def Ready (m : Layout n) (l : Iroha.Ledger) (o : Op n) : Prop :=
  match o.action with
  | .transfer _ j _ | .mint j _ => l.account (m.key o.asset j).account = true
  | _ => True

private theorem fields (ok : step auth s o = some t) :
    allowed s o.asset o.action = true ∧
    (∀ a, t.policy a = if a = o.asset then nextPolicy (s.policy a) o.action else s.policy a) ∧
    (∀ a, t.supply a = if a = o.asset then s.supply a - destroyed o.action + issued o.action
      else s.supply a) ∧
    (∀ a i, t.balance a i = if a = o.asset then
      s.balance a i - debit i o.action + credit i o.action else s.balance a i) := by
  unfold step at ok
  split at ok
  · rename_i grant
    cases ok
    exact ⟨(Bool.and_eq_true _ _).mp grant |>.2, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  · contradiction

/-- No scale assumptions are needed to compare two successes. The host
    removes spent balance rows and reads them back as zero. -/
theorem agree (prior : Matches m s l) (ok : step auth s o = some t)
    (host : (m.event o).apply l = .ok v) : Matches m t v ∧ v.account = l.account := by
  obtain ⟨permit, policies, supplies, balances⟩ := fields ok
  rcases o with ⟨a, act⟩
  cases act with
  | registerOnce =>
    have absent : l.spec (m.id a) = none := by
      simp [allowed] at permit
      simp [prior.spec, Layout.visible, permit.1]
    simp [Layout.event, LedgerEvent.apply, absent] at host
    subst v
    refine ⟨⟨?_, ?_, ?_⟩, rfl⟩
    · intro b
      by_cases eq : b = a <;> simp [eq, prior.spec, policies, nextPolicy, Layout.visible]
    · intro b
      simp [prior.supply, supplies, destroyed, issued]
    · intro b i
      change l.amount (m.key b i) = _
      simp [prior.balances, balances, debit, credit]
  | mint j q =>
    obtain ⟨_, _, specs, accounts, totals, amounts⟩ := Iroha.Ledger.mint_ok host
    refine ⟨⟨?_, ?_, ?_⟩, accounts⟩
    · intro b
      cases choice : s.policy b <;>
        simp [specs, prior.spec, policies, nextPolicy, choice, Layout.visible] <;> split <;> simp
    · intro b
      simp [totals, prior.supply, supplies, m.definition, destroyed, issued]
    · intro b i
      by_cases eq : b = a <;> by_cases same : i = j <;>
        simp [eq, same, amounts, prior.balances, balances, debit, credit]
  | burn i q =>
    obtain ⟨_, _, _, _, specs, accounts, totals, amounts⟩ := Iroha.Ledger.burn_ok host
    refine ⟨⟨?_, ?_, ?_⟩, accounts⟩
    · intro b
      simp [specs, prior.spec, policies, nextPolicy]
    · intro b
      simp [totals, prior.supply, supplies, m.definition, destroyed, issued]
    · intro b j
      by_cases eq : b = a <;> by_cases same : j = i <;>
        simp [eq, same, amounts, prior.balances, balances, debit, credit]
  | transfer i j q =>
    obtain ⟨_, _, _, _, _, totals, specs, accounts, amounts⟩ := Iroha.Ledger.move_ok host
    refine ⟨⟨?_, ?_, ?_⟩, accounts⟩
    · intro b
      simp [specs, prior.spec, policies, nextPolicy]
    · intro b
      simp [totals, prior.supply, supplies, destroyed, issued]
    · intro b k
      have enough := ((exact_step ok).2.1 i).1
      simp only [debit, ite_true] at enough
      by_cases changed : b = a
      · subst b
        by_cases alias : i = j <;> by_cases left : k = i <;> by_cases right : k = j <;>
          simp [amounts, balances, debit, credit, prior.balances] <;> grind
      · simp [amounts, balances, prior.balances, changed]

private theorem exists_event (prior : Matches m s l) (safe : Safe m.scale s)
    (ready : Ready m l o) (ok : step auth s o = some t)
    (qty : AtScale (m.scale o.asset) (amount o.action)) (after : Safe m.scale t) :
    ∃ v, (m.event o).apply l = .ok v := by
  obtain ⟨permit, _, totals, balances⟩ := fields ok
  rcases o with ⟨a, act⟩
  have present (i : Fin n) (active : s.policy a ≠ .absent) :
      l.spec (m.key a i).definition = some (m.spec a) := by
    simp [m.definition, prior.spec, Layout.visible, active]
  obtain ⟨supply, before⟩ := safe.stored a
  obtain ⟨newSupply, resulting⟩ := after.stored a
  cases act with
  | registerOnce =>
    simp [allowed] at permit
    simp [Layout.event, LedgerEvent.apply, prior.spec, Layout.visible, permit.1]
  | transfer i j q =>
    simp [allowed] at permit
    refine NativeQuantities.move (src := m.key a i) (dst := m.key a j)
      (by rw [m.definition, m.definition]) (present i permit.1) ready permit.2.1
      (by rw [prior.balances]; exact permit.2.2) qty
      (by rw [prior.balances]; exact before i) (by rw [prior.balances]; exact before j) ?_
    intro distinct
    have apart : j ≠ i := fun eq => distinct (by rw [eq])
    rw [prior.balances]
    simpa only [Layout.scale, balances, debit, credit, ite_true, apart, ite_false, Nat.sub_zero] using resulting j
  | mint j q =>
    simp [allowed] at permit
    have active : s.policy a ≠ .absent := by rcases permit.1 with h | h <;> simp [h]
    refine NativeQuantities.mint (dst := m.key a j) (q := q) (present j active) ready qty
      (by rw [prior.balances]; exact before j) (by rw [m.definition, prior.supply]; exact supply) ?_ ?_
    · rw [prior.balances]
      simpa only [Layout.scale, balances, debit, credit, ite_true, Nat.sub_zero] using resulting j
    · rw [m.definition, prior.supply]
      simpa only [Layout.scale, totals, issued, destroyed, ite_true, Nat.sub_zero] using newSupply
  | burn i q =>
    simp [allowed] at permit
    exact NativeQuantities.burn (src := m.key a i) (present i permit.1) permit.2.1
      (by rw [prior.balances]; exact permit.2.2.1)
      (by rw [m.definition, prior.supply]; exact permit.2.2.2) qty
      (by rw [prior.balances]; exact before i) (by rw [m.definition, prior.supply]; exact supply)

/-- An accepted checked principal operation has a native execution. -/
theorem instruction (prior : Matches m s l) (safe : Safe m.scale s)
    (ready : Ready m l o) (ok : step (checked m.scale auth) s o = some t) :
    ∃ v, (m.event o).apply l = .ok v ∧ Matches m t v ∧ v.account = l.account := by
  obtain ⟨admitted, qty, after⟩ := (checked_step safe).mp ok
  obtain ⟨v, host⟩ := exists_event prior safe ready admitted qty after
  exact ⟨v, host, agree prior admitted host⟩

private theorem ready_iff (accounts : v.account = l.account) :
    Ready m v o ↔ Ready m l o := by
  unfold Ready
  cases o.action <;> simp [accounts]

/-- Sequential simulation using the actual Iroha replay function.
    The checked admission can account for previously burned supply. -/
theorem batch (prior : Matches m s l) (safe : Safe m.scale s)
    (ready : ∀ o ∈ ops, Ready m l o)
    (ok : run (checked m.scale auth) s ops = some t) :
    ∃ v, Iroha.replay (ops.map m.event) l = .ok v ∧ Matches m t v ∧ v.account = l.account := by
  induction ops generalizing s l with
  | nil =>
    cases ok
    exact ⟨l, rfl, prior, rfl⟩
  | cons o rest ih =>
    obtain ⟨u, move, done⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨next, host, matchU, accounts⟩ := instruction prior safe (ready o (by simp)) move
    have sound := ((checked_step safe).mp move).2.2
    obtain ⟨last, replay, ends, acc⟩ := ih matchU sound
      (fun op mem => (ready_iff accounts).mpr (ready op (.tail o mem))) done
    exact ⟨last, by simp [Iroha.replay, host, replay], ends, acc.trans accounts⟩

open AssetTrace (Invocation execute Mapped Attributed Event)
open AssetHistory (Journal journal total)
open ScaleHistory (guarded planned)

def events (m : Layout n) (rows : Journal n) :=
  (rows.map Prod.snd).map m.event

private theorem final_safe (safe : Safe m.scale s)
    (ok : run (checked m.scale auth) s ops = some t) : Safe m.scale t := by
  induction ops generalizing s with
  | nil => cases ok; exact safe
  | cons first rest ih =>
    obtain ⟨u, head, tail⟩ := Option.bind_eq_some_iff.mp ok
    exact ih ((checked_step safe).mp head).2.2 tail

private theorem prepend (m : Layout n) (x : Invocation n) (rows : Journal n) :
    events m (x.ops.map (x.entry, ·) ++ rows) = x.ops.map m.event ++ events m rows := by
  simp [events, List.map_map, Function.comp_def]

/-- Destination existence is required only for the committed rows.
    An invocation that fails contributes no prefix to native replay. -/
theorem dynamic (prior : Matches m s l) (safe : Safe m.scale s) (xs : List (Invocation n))
    (ready : ∀ row ∈ journal s (guarded m.scale xs), Ready m l row.2) :
    ∃ v, Iroha.replay (events m (journal s (guarded m.scale xs))) l = .ok v ∧
      Matches m (execute s (guarded m.scale xs)) v ∧ v.account = l.account := by
  induction xs generalizing s l with
  | nil => exact ⟨l, rfl, prior, rfl⟩
  | cons x rest ih =>
    cases attempt : run (checked m.scale x.auth) s x.ops with
    | none =>
      have later := ih prior safe (by simpa [guarded, journal, attempt] using ready)
      simpa [guarded, journal, execute, commit, attempt] using later
    | some u =>
      have shape : journal s (guarded m.scale (x :: rest)) =
          x.ops.map (x.entry, ·) ++ journal u (guarded m.scale rest) := by
        simp [guarded, journal, attempt]
      rw [shape] at ready ⊢
      have targets : ∀ o ∈ x.ops, Ready m l o := by
        intro op mem
        exact ready (x.entry, op) (List.mem_append_left _ (List.mem_map.mpr ⟨op, mem, rfl⟩))
      obtain ⟨next, applied, matchU, acc⟩ := batch prior safe targets attempt
      obtain ⟨last, replay, ends, accounts⟩ := ih matchU (final_safe safe attempt)
        (fun row mem => (ready_iff acc).mpr (ready row (List.mem_append_right _ mem)))
      refine ⟨last, ?_, ?_, accounts.trans acc⟩
      · rw [prepend m x, Iroha.replay_append, applied]
        exact replay
      · simpa [guarded, execute, commit, attempt] using ends

/-- Under the static gross issuance bound the *original* ordered journal
    executes natively, even when whole invocations are rejected. -/
theorem history (prior : Matches m s l) (safe : Safe m.scale s) (xs : List (Invocation n))
    (room : Budget m.scale s (planned xs))
    (ready : ∀ row ∈ journal s xs, Ready m l row.2) :
    ∃ v, Iroha.replay (events m (journal s xs)) l = .ok v ∧
      Matches m (execute s xs) v ∧ v.account = l.account := by
  obtain ⟨ends, same⟩ := ScaleHistory.same_history safe room
  rw [← same, ← ends]
  exact dynamic prior safe xs (by rw [same]; exact ready)

/-- Every issued and destroyed unit is counted at the translated definition. -/
theorem totals (m : Layout n) (rows : Journal n) (a : Asset) :
    Iroha.mintedBy (m.id a) (events m rows) = total a issued rows ∧
    Iroha.burnedBy (m.id a) (events m rows) = total a destroyed rows := by
  induction rows with
  | nil => exact ⟨rfl, rfl⟩
  | cons row rest ih =>
    rcases row with ⟨entry, b, act⟩
    simp only [Iroha.mintedBy, Iroha.burnedBy, total, events, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih.1, ih.2]
    cases act <;> simp [Layout.event, Iroha.LedgerEvent.minted, Iroha.LedgerEvent.burned,
      m.definition, issued, destroyed, eq_comm]

theorem no_retirement (m : Layout n) (rows : Journal n) (id : AssetDefId) :
    ∀ event ∈ events m rows, event.retires id = false := by
  intro event mem
  obtain ⟨op, _, rfl⟩ := List.mem_map.mp mem
  cases op with
  | mk asset action => cases action <;> rfl

/-- Exact successful primitive execution, including the event trace and
    the state of keys outside the finite observation map. -/
structure Receipt (entries : List AssetAccess.Entry) (m : Layout n)
    (s : State n) (xs : List (Invocation n)) (l v : Iroha.Ledger) : Prop where
  replay : Iroha.replay (events m (journal s xs)) l = .ok v
  result : Matches m (execute s xs) v
  accounts : v.account = l.account
  frame : ∀ k, k ∉ Iroha.touchedKeys (events m (journal s xs)) → v.amount k = l.amount k
  supply : ∀ d, v.supply d + Iroha.burnedBy d (events m (journal s xs)) =
    l.supply d + Iroha.mintedBy d (events m (journal s xs))
  wallets : ∀ a i, v.amount (m.key a i) + total a (debit i) (journal s xs) =
    l.amount (m.key a i) + total a (credit i) (journal s xs)
  stored : ∀ a,
    Iroha.representable (v.supply (m.id a)) = true ∧ (m.spec a).admits (v.supply (m.id a)) = true ∧
    ∀ i, Iroha.representable (v.amount (m.key a i)) = true ∧
      (m.spec a).admits (v.amount (m.key a i)) = true
  attributed : ∀ event ∈ events m (journal s xs), ∃ e o,
    (e, o) ∈ journal s xs ∧ m.event o = event ∧ Attributed entries e o ∧
    Event s xs (fun root op => root = e ∧ op = o) ∧
    Iroha.representable (amount o.action) = true ∧
    (m.spec o.asset).admits (amount o.action) = true

def Checked (entries : List AssetAccess.Entry) : Prop :=
  ∀ {n : Nat} (m : Layout n) (s : State n) (xs : List (Invocation n)) (l : Iroha.Ledger),
    Mapped entries xs → Matches m s l → Safe m.scale s → Budget m.scale s (planned xs) →
    (∀ row ∈ journal s xs, Ready m l row.2) → ∃ v, Receipt entries m s xs l v

theorem verified {entries : List AssetAccess.Entry} (pass : AssetAccess.approved entries) :
    Checked entries := by
  intro n m s xs l mapped prior safe room ready
  obtain ⟨v, replay, ends, accounts⟩ := history prior safe xs room ready
  obtain ⟨final, _, reconciled⟩ := ScaleHistory.history safe room
  refine ⟨v, replay, ends, accounts, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun k absent => Iroha.replay_frame replay absent (no_retirement m _ k.definition)
  · exact fun d => Iroha.replay_supply replay d (no_retirement m _ d)
  · intro a i
    rw [ends.balances, prior.balances]
    exact (reconciled a).1.wallets i
  · intro a
    obtain ⟨supply, wallets⟩ := final.stored a
    rw [ends.supply]
    have fits := NativeQuantities.host (spec := m.spec a) supply
    refine ⟨fits.1, fits.2, fun i => ?_⟩
    rw [ends.balances]
    exact NativeQuantities.host (wallets i)
  · intro event mem
    obtain ⟨op, seen, rfl⟩ := List.mem_map.mp mem
    obtain ⟨⟨e, o⟩, row, rfl⟩ := List.mem_map.mp seen
    obtain ⟨authentic, fits, witness⟩ := ScaleHistory.recorded pass mapped safe room row
    exact ⟨e, o, row, rfl, authentic, witness, NativeQuantities.host fits⟩

end SoraSwap.NativeScale

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeScale.agree, `SoraSwap.NativeScale.instruction,
      `SoraSwap.NativeScale.batch, `SoraSwap.NativeScale.dynamic, `SoraSwap.NativeScale.history,
      `SoraSwap.NativeScale.totals, `SoraSwap.NativeScale.no_retirement, `SoraSwap.NativeScale.verified] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked native replay and account balances for committed principal events"
