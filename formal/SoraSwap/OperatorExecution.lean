/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Staking
import SoraSwap.Ledger

/-!
OperatorRegistry for arbitrary finite service keys and ledger accounts.
Assume authenticated role grants, faithful service and asset lookups, stable
positive asset ticks, representable arithmetic, and atomic ledger behavior.
Health and quantities use units of 10⁻²⁸. Track the health threshold bit used
by the registry. Staking.Operator's two cash fields are bookkeeping amounts.
Actual holdings at a vault include every service sharing that asset and account.

The source prohibits self-transfers. It does not prohibit a fee payer or
operator from also being a vault. The exact flow identity includes these
aliases. Solvency additionally requires payers to spend only free balances.
-/
namespace SoraSwap.OperatorExecution
open Ledger
open Staking.Operator (Event)
variable {n m : Nat}

structure Terms (n : Nat) where
  owner : Fin n
  bond : Asset
  bondVault : Fin n
  fee : Asset
  feeVault : Fin n
  minimum : Nat

structure Service (n : Nat) where
  terms : Terms n
  funds : Staking.Operator.State
  last : Nat

structure State (n m : Nat) where
  ledger : Ledger.State n
  delay : Option Nat
  book : Fin m → Option (Service n)

inductive Role
  | admin | assetOps | entry
  deriving DecidableEq

structure Context (n : Nat) where
  actor : Fin n
  now : Nat
  granted : Role → Bool
  auth : Admit n

inductive Task
  | bond (q : Nat)
  | request (q : Nat)
  | withdraw
  | heartbeat (slot : Nat) (health : Int)
  | accrue (q : Nat)
  | claim

inductive Call (n m : Nat)
  | register (id : Fin m) (terms : Terms n)
  | setDelay (slots : Nat)
  | act (id : Fin m) (task : Task)

inductive Flow (n : Nat)
  | none
  | deposit (coin : Asset) (src dst : Fin n) (amount : Nat)
  | release (coin : Asset) (src dst : Fin n) (amount : Nat)

structure Plan (n : Nat) where
  next : Service n
  event : Event
  flow : Flow n

structure Receipt (n m : Nat) where
  event : Option (Fin m × Event)
  flow : Flow n

structure Result (n m : Nat) where
  state : State n m
  receipt : Receipt n m

namespace Projection

def initial (l : Ledger.State n) : State n m := ⟨l, none, fun _ => none⟩

def put (s : State n m) (id : Fin m) (x : Service n) :=
  fun j => if j = id then some x else s.book j

def role : Call n m → Role
  | .register .. | .setDelay .. => .admin
  | .act _ (.heartbeat ..) => .entry
  | .act _ _ => .assetOps

def delaySlots (delay : Option Nat) := delay.getD 7200

def prepare (tick : Asset → Nat) (delay : Option Nat) (ctx : Context n) (x : Service n) :
    Task → Option (Plan n)
  | .bond q =>
    let f := x.funds
    let bonded := f.bonded + q
    let next := { f with
      bonded, bondCash := f.bondCash + q,
      jailed := if bonded ≥ x.terms.minimum ∧ f.healthy then false else f.jailed }
    if x.terms.owner = ctx.actor ∧ q > 0 then
      some ⟨{ x with funds := next }, .bond ctx.actor.val q,
        .deposit x.terms.bond ctx.actor x.terms.bondVault q⟩
    else none
  | .request q =>
    let f := x.funds
    let unit := tick x.terms.bond
    let remaining := f.bonded - q
    let next := { f with
      bonded := remaining, pending := f.pending + q, due := ctx.now + delaySlots delay,
      jailed := if remaining < x.terms.minimum then true else f.jailed }
    if x.terms.owner = ctx.actor ∧ q > 0 ∧ q ≤ f.bonded ∧ q / unit * unit = q then
      some ⟨{ x with funds := next }, .request ctx.actor.val ctx.now q, .none⟩
    else none
  | .withdraw =>
    let f := x.funds
    let next := { f with pending := 0, bondCash := f.bondCash - f.pending }
    if x.terms.owner = ctx.actor ∧ f.pending > 0 ∧ ctx.now ≥ f.due then
      some ⟨{ x with funds := next }, .withdraw ctx.actor.val ctx.now f.pending,
        .release x.terms.bond x.terms.bondVault ctx.actor f.pending⟩
    else none
  | .heartbeat slot health =>
    let healthy := decide (health ≥ 5000 * 10^28)
    let next := { x.funds with healthy, jailed := !healthy }
    if x.terms.owner = ctx.actor ∧ x.funds.bonded ≥ x.terms.minimum ∧
        slot > x.last ∧ slot ≤ ctx.now ∧ health ≥ 0 ∧ health ≤ 10000 * 10^28 then
      some ⟨{ x with funds := next, last := slot }, .heartbeat ctx.actor.val, .none⟩
    else none
  | .accrue q =>
    let next := { x.funds with fees := x.funds.fees + q, feeCash := x.funds.feeCash + q }
    if q > 0 then
      some ⟨{ x with funds := next }, .accrue q, .deposit x.terms.fee ctx.actor x.terms.feeVault q⟩
    else none
  | .claim =>
    let f := x.funds
    let next := { f with fees := 0, feeCash := f.feeCash - f.fees }
    if x.terms.owner = ctx.actor ∧ f.jailed = false ∧ f.fees > 0 then
      some ⟨{ x with funds := next }, .claim ctx.actor.val f.fees,
        .release x.terms.fee x.terms.feeVault ctx.actor f.fees⟩
    else none

def move (auth : Admit n) (l : Ledger.State n) : Flow n → Option (Ledger.State n)
  | .none => some l
  | .deposit a src dst q | .release a src dst q =>
    if src ≠ dst then step auth l ⟨a, .transfer src dst q⟩ else none

def silent : Receipt n m := ⟨none, .none⟩

def perform (tick : Asset → Nat) (ctx : Context n) (s : State n m) : Call n m → Option (Result n m)
  | .register id terms =>
    if (s.book id).isNone ∧ terms.minimum > 0 then
      some ⟨{ s with book := put s id ⟨terms, Staking.Operator.initial, 0⟩ }, silent⟩
    else none
  | .setDelay slots =>
    if slots ≥ 1 ∧ slots ≤ 1000000 then some ⟨{ s with delay := some slots }, silent⟩ else none
  | .act id task => (s.book id).bind fun x =>
    (prepare tick s.delay ctx x task).bind fun p =>
      (move ctx.auth s.ledger p.flow).map fun out =>
        ⟨{ s with ledger := out, book := put s id p.next }, ⟨some (id, p.event), p.flow⟩⟩

def execute (tick : Asset → Nat) (ctx : Context n) (s : State n m) (call : Call n m) :=
  if ctx.granted (role call) then perform tick ctx s call else none

def applyCall (tick : Asset → Nat) (ctx : Context n) (s : State n m) (call : Call n m) :=
  (execute tick ctx s call).getD ⟨s, silent⟩

end Projection

open Projection
variable {tick : Asset → Nat} {ctx : Context n} {s t : State n m} {out : Result n m}
  {id : Fin m} {call : Call n m} {task : Task} {p : Plan n} {x : Service n}
  {q : Nat} {terms : Terms n} {l u : Ledger.State n} {flow : Flow n} {auth : Admit n}

theorem authorized (ok : execute tick ctx s call = some out) :
    ctx.granted (role call) = true ∧ perform tick ctx s call = some out := by
  unfold execute at ok
  split at ok
  · exact ⟨by assumption, ok⟩
  · contradiction

theorem rollback (failed : execute tick ctx s call = none) :
    applyCall tick ctx s call = ⟨s, silent⟩ := by simp [applyCall, failed]

theorem acted (ok : execute tick ctx s (.act id task) = some out) :
    ∃ x p l, s.book id = some x ∧ prepare tick s.delay ctx x task = some p ∧
      move ctx.auth s.ledger p.flow = some l ∧
      out = ⟨{ s with ledger := l, book := put s id p.next }, ⟨some (id, p.event), p.flow⟩⟩ := by
  obtain ⟨x, seen, result⟩ := Option.bind_eq_some_iff.mp (authorized ok).2
  obtain ⟨p, plan, result⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨l, moved, rfl⟩ := Option.map_eq_some_iff.mp result
  exact ⟨x, p, l, seen, plan, moved, rfl⟩

theorem denied (seen : s.book id = some x) (plan : prepare tick s.delay ctx x task = some p)
    (deny : move ctx.auth s.ledger p.flow = none) :
    applyCall tick ctx s (.act id task) = ⟨s, silent⟩ := by
  apply rollback
  simp [execute, perform, seen, plan, deny]

def Limit (delay : Option Nat) := 1 ≤ delaySlots delay ∧ delaySlots delay ≤ 1000000

def config (tick : Asset → Nat) (x : Service n) (positive : 0 < x.terms.minimum)
    (precision : 0 < tick x.terms.bond) : Staking.Operator.Config :=
  ⟨x.terms.owner.val, x.terms.minimum, tick x.terms.bond, positive, precision⟩

structure Valid (tick : Asset → Nat) (x : Service n) : Prop where
  positive : 0 < x.terms.minimum
  precision : 0 < tick x.terms.bond
  funds : Staking.Operator.Sound (config tick x positive precision) x.funds

structure Sound (tick : Asset → Nat) (s : State n m) : Prop where
  backed : Backed s.ledger
  delay : Limit s.delay
  records : ∀ i x, s.book i = some x → Valid tick x

/-- Recover the registered service's original allocation transition from
    the actual amount, slot, heartbeat and caller guards. -/
theorem refinement {delay : Option Nat} (safe : Valid tick x) (bounded : Limit delay)
    (plan : prepare tick delay ctx x task = some p) :
    p.next.terms = x.terms ∧
      Staking.Operator.Step (config tick x safe.positive safe.precision) x.funds p.event p.next.funds := by
  cases task <;> simp only [prepare] at plan <;> split at plan <;> try contradiction
  all_goals rename_i guard; cases plan; refine ⟨rfl, ?_⟩
  · rw [← guard.1]
    exact .bond _ guard.2
  · rw [← guard.1]
    exact .request _ _ delay guard.2.1 guard.2.2.1
      ⟨_, guard.2.2.2.symm.trans (Nat.mul_comm _ _)⟩ bounded
  · rw [← guard.1]
    exact .withdraw _ guard.2.1 guard.2.2
  · rw [← guard.1]
    exact .heartbeat _ guard.2.1
  · exact .accrue _ guard
  · rw [← guard.1]
    exact .claim guard.2.1 guard.2.2

private theorem updated {delay : Option Nat} (safe : Valid tick x) (bounded : Limit delay)
    (plan : prepare tick delay ctx x task = some p) : Valid tick p.next := by
  obtain ⟨same, transition⟩ := refinement safe bounded plan
  refine ⟨by rw [same]; exact safe.positive, by rw [same]; exact safe.precision, ?_⟩
  have next := Staking.Operator.preserves safe.funds transition
  simpa [Staking.Operator.Sound, config, same] using next

def amountAt (a : Asset) (i : Fin n) (coin : Asset) (wallet : Fin n) (q : Nat) :=
  if a = coin ∧ i = wallet then q else 0

def allocation (a : Asset) (i : Fin n) (x : Service n) :=
  amountAt a i x.terms.bond x.terms.bondVault x.funds.bondCash +
  amountAt a i x.terms.fee x.terms.feeVault x.funds.feeCash

def owed (s : State n m) (a : Asset) (i : Fin n) :=
  ((List.finRange m).map fun j => ((s.book j).map (allocation a i)).getD 0).sum

def Solvent (s : State n m) := ∀ a i, owed s a i ≤ s.ledger.balance a i

def charged (a : Asset) (i : Fin n) : Flow n → Nat
  | .deposit coin src _ q => amountAt a i coin src q
  | _ => 0

def received (a : Asset) (i : Fin n) : Flow n → Nat
  | .release coin _ dst q => amountAt a i coin dst q
  | _ => 0

def entered (a : Asset) (i : Fin n) : Flow n → Nat
  | .deposit coin _ dst q => amountAt a i coin dst q
  | _ => 0

def released (a : Asset) (i : Fin n) : Flow n → Nat
  | .release coin src _ q => amountAt a i coin src q
  | _ => 0

private theorem weighted {delay : Option Nat} (safe : Valid tick x)
    (plan : prepare tick delay ctx x task = some p) (a : Asset) (i : Fin n) :
    allocation a i p.next + released a i p.flow = allocation a i x + entered a i p.flow := by
  have cash := safe.funds.1
  have fees := safe.funds.2.2.1
  cases task <;> simp only [prepare] at plan <;> split at plan <;> try contradiction
  all_goals
    cases plan
    simp only [allocation, amountAt, entered, released]
    repeat' first | rfl | split
    all_goals omega

structure Effects (l u : Ledger.State n) (flow : Flow n) : Prop where
  backed : Backed l → Backed u
  supply : u.supply = l.supply
  exact : ∀ a i, u.balance a i + charged a i flow + released a i flow =
    l.balance a i + received a i flow + entered a i flow

theorem ledger_effect (ok : move auth l flow = some u) : Effects l u flow := by
  cases flow with
  | none => cases ok; exact ⟨fun b => b, rfl, fun _ _ => rfl⟩
  | deposit coin src dst q | release coin src dst q =>
    all_goals
      rw [move] at ok
      split at ok
      · refine ⟨Ledger.preserves ok, ?_, ?_⟩
        · funext a
          by_cases h : a = coin
          · simpa [h, issued, destroyed] using (exact_step ok).2.2
          · exact (frame ok a h).2.1
        · intro a i
          by_cases h : a = coin
          · simpa [charged, released, entered, received, h, amountAt, debit, credit] using
              ((exact_step ok).2.1 i).2
          · simp [charged, released, entered, received, amountAt, h, (frame ok a h).2.2]
      · contradiction

private theorem changed {y : Service n} (book : t.book = put s id y) (a : Asset) (i : Fin n) :
    owed t a i + ((s.book id).map (allocation a i)).getD 0 = owed s a i + allocation a i y := by
  have h := sum_change (fun j => ((t.book j).map (allocation a i)).getD 0)
    (fun j => ((s.book j).map (allocation a i)).getD 0) id (fun j away => by simp [book, put, away])
    _ (List.nodup_finRange m) (List.mem_finRange id)
  have here : t.book id = some y := by simp [book, put]
  simpa only [owed, here, Option.map_some, Option.getD_some] using h

def Stable (s t : State n m) :=
  ∀ i x, s.book i = some x → ∃ y, t.book i = some y ∧ y.terms = x.terms ∧ x.last ≤ y.last

structure Preserved (tick : Asset → Nat) (s : State n m) (out : Result n m) : Prop where
  sound : Sound tick out.state
  stable : Stable s out.state
  supply : out.state.ledger.supply = s.ledger.supply
  flow : ∀ a i, out.state.ledger.balance a i + owed s a i + charged a i out.receipt.flow =
    s.ledger.balance a i + owed out.state a i + received a i out.receipt.flow

theorem initialized (tick : Asset → Nat) (m : Nat) (h : Backed l) :
    Sound tick (initial (m := m) l) ∧ Solvent (initial (m := m) l) := by
  refine ⟨⟨h, by change 1 ≤ 7200 ∧ 7200 ≤ 1000000; decide, fun _ _ h => by contradiction⟩, ?_⟩
  have zero (xs : List (Fin m)) : (xs.map (fun _ => 0 : Fin m → Nat)).sum = 0 := by
    induction xs <;> simp_all
  intro a i
  simp [owed, initial, zero]

theorem registered (ok : execute tick ctx s (.register id terms) = some out) :
    ctx.granted .admin ∧ s.book id = none ∧ 0 < terms.minimum ∧
    out = ⟨{ s with book := put s id ⟨terms, Staking.Operator.initial, 0⟩ }, silent⟩ := by
  obtain ⟨grant, result⟩ := authorized ok
  rw [perform] at result
  split at result
  · rename_i guard
    exact ⟨grant, Option.isNone_iff_eq_none.mp guard.1, guard.2, (Option.some.inj result).symm⟩
  · contradiction

theorem delay_change (ok : execute tick ctx s (.setDelay q) = some out) :
    ctx.granted .admin ∧ 1 ≤ q ∧ q ≤ 1000000 ∧ out = ⟨{ s with delay := some q }, silent⟩ := by
  obtain ⟨grant, result⟩ := authorized ok
  rw [perform] at result
  split at result
  · rename_i guard
    exact ⟨grant, guard.1, guard.2, (Option.some.inj result).symm⟩
  · contradiction

private theorem monotone {delay : Option Nat}
    (plan : prepare tick delay ctx x task = some p) : x.last ≤ p.next.last := by
  cases task <;> simp only [prepare] at plan <;> split at plan <;> try contradiction
  all_goals rename_i guard; cases plan; first | exact Nat.le_refl _ | exact Nat.le_of_lt guard.2.2.1

theorem preserves (scales : ∀ a, 0 < tick a) (safe : Sound tick s)
    (ok : execute tick ctx s call = some out) : Preserved tick s out := by
  cases call with
  | register id terms =>
    obtain ⟨_, fresh, positive, rfl⟩ := registered ok
    refine ⟨⟨safe.backed, safe.delay, ?_⟩, ?_, rfl, ?_⟩
    · intro j x seen
      by_cases same : j = id
      · simp only [put, same, ite_true, Option.some.injEq] at seen
        subst x
        exact ⟨positive, scales _, Staking.Operator.registered _⟩
      · exact safe.records j x (by simpa [put, same] using seen)
    · intro j x seen
      have away : j ≠ id := by intro same; simp [same, fresh] at seen
      exact ⟨x, by simp [put, away, seen], rfl, Nat.le_refl _⟩
    · intro a i
      have h := changed (s := s) (t := { s with book := put s id ⟨terms, Staking.Operator.initial, 0⟩ })
        (id := id) (y := ⟨terms, Staking.Operator.initial, 0⟩) rfl a i
      simp [fresh, allocation, amountAt, Staking.Operator.initial] at h
      simp [silent, charged, received]
      exact h.symm
  | setDelay q =>
    obtain ⟨_, enough, limit, rfl⟩ := delay_change ok
    exact ⟨⟨safe.backed, ⟨enough, limit⟩, safe.records⟩,
      fun i x seen => ⟨x, seen, rfl, Nat.le_refl _⟩, rfl, fun _ _ => rfl⟩
  | act id task =>
    obtain ⟨a, plan, l, seen, prep, moved, rfl⟩ := acted ok
    have service := safe.records id a seen
    have effect := ledger_effect moved
    have sameTerms := (refinement service safe.delay prep).1
    refine ⟨⟨effect.backed safe.backed, safe.delay, ?_⟩, ?_, effect.supply, ?_⟩
    · intro j y found
      by_cases same : j = id
      · simp only [put, same, ite_true, Option.some.injEq] at found
        subst y
        exact updated service safe.delay prep
      · exact safe.records j y (by simpa [put, same] using found)
    · intro j y found
      by_cases same : j = id
      · subst j
        cases Option.some.inj (seen.symm.trans found)
        exact ⟨plan.next, by simp [put], sameTerms, monotone prep⟩
      · exact ⟨y, by simp [put, same, found], rfl, Nat.le_refl _⟩
    · intro coin i
      have sum := changed (s := s) (t := { s with ledger := l, book := put s id plan.next })
        (id := id) (y := plan.next) rfl coin i
      rw [seen] at sum
      simp only [Option.map_some, Option.getD_some] at sum
      have payment := effect.exact coin i
      have liability := weighted service prep coin i
      dsimp only
      omega

theorem attempted (scales : ∀ a, 0 < tick a) (safe : Sound tick s) (ctx : Context n) (call : Call n m) :
    Preserved tick s (applyCall tick ctx s call) := by
  unfold applyCall
  cases h : execute tick ctx s call with
  | none => exact ⟨safe, fun i x seen => ⟨x, seen, rfl, Nat.le_refl _⟩, rfl, fun _ _ => rfl⟩
  | some out => exact preserves scales safe h

/-- The rule can always be True for the unconditional balance identity.
    Each attempted call adds a receipt, newest first, silent on failure. -/
inductive History (tick : Asset → Nat) (rule : State n m → Context n → Prop)
    (s : State n m) : List (Receipt n m) → State n m → Prop where
  | start : History tick rule s [] s
  | next {t : State n m} {xs : List (Receipt n m)} (prev : History tick rule s xs t)
      (ctx : Context n) (call : Call n m) (admission : rule t ctx) :
      History tick rule s ((applyCall tick ctx t call).receipt :: xs) (applyCall tick ctx t call).state

variable {xs : List (Receipt n m)} {rule : State n m → Context n → Prop}

def paidBy (a : Asset) (i : Fin n) (xs : List (Receipt n m)) :=
  (xs.map fun r => charged a i r.flow).sum

def paidTo (a : Asset) (i : Fin n) (xs : List (Receipt n m)) :=
  (xs.map fun r => received a i r.flow).sum

theorem accounting (scales : ∀ a, 0 < tick a) (safe : Sound tick s)
    (calls : History tick rule s xs t) :
    Sound tick t ∧ Stable s t ∧ t.ledger.supply = s.ledger.supply ∧
    ∀ a i, t.ledger.balance a i + owed s a i + paidBy a i xs =
      s.ledger.balance a i + owed t a i + paidTo a i xs := by
  induction calls with
  | start => exact ⟨safe, fun _ _ seen => ⟨_, seen, rfl, Nat.le_refl _⟩, rfl, fun _ _ => rfl⟩
  | @next t xs _ ctx call _ ih =>
    have change := attempted scales ih.1 ctx call
    refine ⟨change.sound, ?_, change.supply.trans ih.2.2.1, ?_⟩
    · intro i x seen
      obtain ⟨a, old, same, time⟩ := ih.2.1 i x seen
      obtain ⟨b, fresh, terms, later⟩ := change.stable i a old
      exact ⟨b, fresh, terms.trans same, Nat.le_trans time later⟩
    · intro a i
      have h := ih.2.2.2 a i
      have f := change.flow a i
      simp only [paidBy, paidTo, List.map_cons, List.sum_cons] at h ⊢
      omega

/-- The exact endpoint criterion also covers histories whose payers use
    vault accounts. Only net external receipts and spending affect surplus. -/
theorem solvency_iff (scales : ∀ a, 0 < tick a) (safe : Sound tick s)
    (calls : History tick rule s xs t) :
    Solvent t ↔ ∀ a i, owed s a i + paidBy a i xs ≤ s.ledger.balance a i + paidTo a i xs := by
  have exactFlow := (accounting scales safe calls).2.2.2
  constructor <;> intro h a i <;> specialize h a i <;> specialize exactFlow a i <;> omega

/-- A host that admits an inbound bond or fee from an account also acting
    as a vault must protect that account's existing allocations. -/
def FreeFunds (s : State n m) (ctx : Context n) :=
  ∀ a dst q, ctx.auth s.ledger ⟨a, .transfer ctx.actor dst q⟩ = true →
    q ≤ s.ledger.balance a ctx.actor - owed s a ctx.actor

private theorem payer {delay : Option Nat} {a : Asset} {src dst : Fin n}
    (prep : prepare tick delay ctx x task = some p) (flow : p.flow = .deposit a src dst q) :
    src = ctx.actor := by
  cases task <;> simp only [prepare] at prep <;> split at prep <;> try contradiction
  all_goals cases prep; cases flow <;> rfl

private theorem protects (free : FreeFunds s ctx) (call : Call n m) (a : Asset) (i : Fin n) :
    charged a i (applyCall tick ctx s call).receipt.flow ≤ s.ledger.balance a i - owed s a i := by
  unfold applyCall
  cases h : execute tick ctx s call with
  | none => exact Nat.zero_le _
  | some out =>
    cases call with
    | register _ _ =>
      obtain ⟨_, _, _, rfl⟩ := registered h
      exact Nat.zero_le _
    | setDelay _ =>
      obtain ⟨_, _, _, rfl⟩ := delay_change h
      exact Nat.zero_le _
    | act id task =>
      obtain ⟨x, p, l, _, prep, moved, rfl⟩ := acted h
      dsimp only [Option.getD_some]
      cases f : p.flow with
      | none | release => exact Nat.zero_le _
      | deposit coin src dst q =>
        have same := payer prep f
        rw [f, move] at moved
        split at moved
        · simp only [charged, amountAt]
          split
          · rename_i pair
            rw [pair.1, pair.2]
            subst src
            exact free coin dst q (exact_step moved).1
          · exact Nat.zero_le _
        · contradiction

theorem solvent (scales : ∀ a, 0 < tick a) (safe : Sound tick s) (held : Solvent s)
    (calls : History tick FreeFunds s xs t) : Solvent t := by
  induction calls with
  | start => exact held
  | @next t xs prev ctx call free ih =>
    intro a i
    have prior := (accounting scales safe prev).1
    have net := (attempted scales prior ctx call).flow a i
    have spent := protects (tick := tick) free call a i
    have cash := ih a i
    omega

inductive Right
  | pending | fees

def amount (r : Right) (f : Staking.Operator.State) :=
  match r with | .pending => f.pending | .fees => f.fees

def available (r : Right) (s : State n m) (id : Fin m) :=
  ((s.book id).map fun x => amount r x.funds).getD 0

def increase : Right → Event → Nat
  | .pending, .request _ _ q | .fees, .accrue q => q
  | _, _ => 0

def paid : Right → Event → Nat
  | .pending, .withdraw _ _ q | .fees, .claim _ q => q
  | _, _ => 0

def forId (id : Fin m) (f : Event → Nat) (r : Receipt n m) :=
  match r.event with
  | some (j, e) => if j = id then f e else 0
  | none => 0

private theorem balances (r : Right) (i : Fin m) (tick : Asset → Nat) (ctx : Context n)
    (s : State n m) (call : Call n m) :
    let t := applyCall tick ctx s call
    available r t.state i + forId i (paid r) t.receipt =
      available r s i + forId i (increase r) t.receipt := by
  unfold applyCall
  cases h : execute tick ctx s call with
  | none => rfl
  | some out =>
    cases call with
    | register id terms =>
      obtain ⟨_, fresh, _, rfl⟩ := registered h
      by_cases same : i = id
      · cases r <;> simp [available, forId, silent, put, same, fresh, amount, Staking.Operator.initial]
      · simp [available, forId, silent, put, same]
    | setDelay _ =>
      obtain ⟨_, _, _, rfl⟩ := delay_change h
      rfl
    | act id task =>
      obtain ⟨x, p, l, seen, prep, _, rfl⟩ := acted h
      by_cases same : i = id
      · subst i
        simp only [available, Option.getD_some, put, ite_true, seen, Option.map_some, forId]
        cases task <;> simp only [prepare] at prep <;> split at prep <;> try contradiction
        all_goals cases prep; cases r <;> simp [amount, paid, increase]
      · simp [available, forId, put, same, Ne.symm same]

/-- Pending withdrawals and accrued fees balance independently, including
    when both assets, or their custody addresses, coincide. -/
theorem rights (calls : History tick rule s xs t) (r : Right) (i : Fin m) :
    available r t i + (xs.map (forId i (paid r))).sum =
    available r s i + (xs.map (forId i (increase r))).sum := by
  induction calls with
  | start => rfl
  | @next t xs _ ctx call _ ih =>
    have step := balances r i tick ctx t call
    dsimp only at step
    simp only [List.map_cons, List.sum_cons]
    omega

theorem request (safe : Sound tick s) (ok : execute tick ctx s (.act id (.request q)) = some out) :
    ∃ x y, s.book id = some x ∧ out.state.book id = some y ∧
      ctx.actor = x.terms.owner ∧ 0 < q ∧ tick x.terms.bond ∣ q ∧
      y.funds.bonded + q = x.funds.bonded ∧ y.funds.pending = x.funds.pending + q ∧
      y.funds.due = ctx.now + delaySlots s.delay ∧
      ctx.now < y.funds.due ∧ y.funds.due ≤ ctx.now + 1000000 ∧
      (y.funds.bonded < x.terms.minimum → y.funds.jailed) ∧ out.state.ledger = s.ledger := by
  obtain ⟨a, p, l, seen, prep, moved, rfl⟩ := acted ok
  have step := (refinement (safe.records id a seen) safe.delay prep).2
  simp only [prepare] at prep
  split at prep
  · rename_i guard
    cases prep
    obtain ⟨_, pos, precise, bonded, pending, _, later, cap, jailed⟩ := Staking.Operator.unbond step
    refine ⟨a, _, seen, by simp [put], guard.1.symm, pos, precise, bonded, pending,
      rfl, later, cap, jailed, (Option.some.inj moved).symm⟩
  · contradiction

theorem heartbeat {slot : Nat} {health : Int}
    (ok : execute tick ctx s (.act id (.heartbeat slot health)) = some out) :
    ∃ x y, s.book id = some x ∧ out.state.book id = some y ∧
      ctx.actor = x.terms.owner ∧ x.terms.minimum ≤ x.funds.bonded ∧
      x.last < slot ∧ slot ≤ ctx.now ∧ 0 ≤ health ∧ health ≤ 10000 * 10^28 ∧
      y.last = slot ∧ (y.funds.jailed = false ↔ 5000 * 10^28 ≤ health) ∧
      out.state.ledger = s.ledger := by
  obtain ⟨a, p, l, seen, prep, moved, rfl⟩ := acted ok
  simp only [prepare] at prep
  split at prep
  · rename_i guard
    obtain ⟨same, enough, newer, past, low, high⟩ := guard
    cases prep
    exact ⟨a, { a with last := slot, funds := { a.funds with
        healthy := decide (health ≥ 5000 * 10^28), jailed := !decide (health ≥ 5000 * 10^28) } },
      seen, by simp [put], same.symm, enough, newer, past, low, high,
      rfl, by simp, (Option.some.inj moved).symm⟩
  · contradiction

theorem withdrawal (safe : Sound tick s) (ok : execute tick ctx s (.act id .withdraw) = some out) :
    ∃ x, s.book id = some x ∧ ctx.actor = x.terms.owner ∧ x.funds.due ≤ ctx.now ∧
      0 < x.funds.pending ∧ tick x.terms.bond ∣ x.funds.pending ∧
      available .pending out.state id = 0 ∧ x.terms.bondVault ≠ ctx.actor ∧
      step ctx.auth s.ledger ⟨x.terms.bond, .transfer x.terms.bondVault ctx.actor x.funds.pending⟩ =
        some out.state.ledger := by
  obtain ⟨a, p, l, seen, prep, moved, rfl⟩ := acted ok
  have valid := safe.records id a seen
  have transition := (refinement valid safe.delay prep).2
  simp only [prepare] at prep
  split at prep
  · rename_i guard
    cases prep
    obtain ⟨_, due, pos, _, aligned, _, _⟩ := Staking.Operator.withdrawal valid.funds transition
    simp only [move] at moved
    split at moved
    · exact ⟨a, seen, guard.1.symm, due, pos, aligned, by simp [available, put, amount], by assumption, moved⟩
    · contradiction
  · contradiction

theorem fee_claim (safe : Sound tick s) (ok : execute tick ctx s (.act id .claim) = some out) :
    ∃ x, s.book id = some x ∧ ctx.actor = x.terms.owner ∧ x.funds.jailed = false ∧
      x.terms.minimum ≤ x.funds.bonded ∧ x.funds.healthy ∧ 0 < x.funds.fees ∧
      available .fees out.state id = 0 ∧ x.terms.feeVault ≠ ctx.actor ∧
      step ctx.auth s.ledger ⟨x.terms.fee, .transfer x.terms.feeVault ctx.actor x.funds.fees⟩ =
        some out.state.ledger := by
  obtain ⟨a, p, l, seen, prep, moved, rfl⟩ := acted ok
  have valid := safe.records id a seen
  have transition := (refinement valid safe.delay prep).2
  simp only [prepare] at prep
  split at prep
  · rename_i guard
    cases prep
    obtain ⟨_, enough, healthy, _, pos, _⟩ := Staking.Operator.fee_claim valid.funds transition
    simp only [move] at moved
    split at moved
    · exact ⟨a, seen, guard.1.symm, guard.2.1, enough, healthy, pos,
        by simp [available, put, amount], by assumption, moved⟩
    · contradiction
  · contradiction

theorem bonded (ok : execute tick ctx s (.act id (.bond q)) = some out) :
    ∃ x, s.book id = some x ∧ ctx.actor = x.terms.owner ∧ 0 < q ∧ ctx.actor ≠ x.terms.bondVault ∧
      (out.state.book id).map (fun y => y.funds.bonded) = some (x.funds.bonded + q) ∧
      step ctx.auth s.ledger ⟨x.terms.bond, .transfer ctx.actor x.terms.bondVault q⟩ =
        some out.state.ledger := by
  obtain ⟨a, p, l, seen, prep, moved, rfl⟩ := acted ok
  simp only [prepare] at prep
  split at prep
  · rename_i guard
    cases prep
    simp only [move] at moved
    split at moved
    · exact ⟨a, seen, guard.1.symm, guard.2, by assumption, by simp [put], moved⟩
    · contradiction
  · contradiction

/-- Any admitted caller can pay fees into a service, including while jailed.
    The payout destination on a later claim is still the operator owner. -/
theorem accrued (ok : execute tick ctx s (.act id (.accrue q)) = some out) :
    ∃ x, s.book id = some x ∧ 0 < q ∧ ctx.actor ≠ x.terms.feeVault ∧
      available .fees out.state id = x.funds.fees + q ∧
      step ctx.auth s.ledger ⟨x.terms.fee, .transfer ctx.actor x.terms.feeVault q⟩ =
        some out.state.ledger := by
  obtain ⟨a, p, l, seen, prep, moved, rfl⟩ := acted ok
  simp only [prepare] at prep
  split at prep
  · rename_i guard
    cases prep
    simp only [move] at moved
    split at moved
    · exact ⟨a, seen, guard, by assumption, by simp [put, available, amount], moved⟩
    · contradiction
  · contradiction

def collect : Right → Task
  | .pending => .withdraw
  | .fees => .claim

private theorem cleared {r : Right} (safe : Sound tick s)
    (ok : execute tick ctx s (.act id (collect r)) = some out) :
    0 < available r s id ∧ available r out.state id = 0 := by
  cases r with
  | pending =>
    obtain ⟨a, seen, _, _, pos, _, zero, _⟩ := withdrawal safe ok
    exact ⟨by simpa [available, seen, amount] using pos, zero⟩
  | fees =>
    obtain ⟨a, seen, _, _, _, _, pos, zero, _⟩ := fee_claim safe ok
    exact ⟨by simpa [available, seen, amount] using pos, zero⟩

/-- After a successful collection, replay is impossible until a new
    unbond request or fee deposit for this same service, respectively. -/
theorem no_replay {r : Right} (scales : ∀ a, 0 < tick a) (safe : Sound tick s)
    (ok : execute tick ctx s (.act id (collect r)) = some out)
    (later : History tick rule out.state xs t)
    (nothing : (xs.map (forId id (increase r))).sum = 0) (other : Context n) :
    execute tick other t (.act id (collect r)) = none := by
  have prior := (cleared safe ok).2
  have balance := rights later r id
  have valid := (accounting scales (preserves scales safe ok).sound later).1
  cases h : execute tick other t (.act id (collect r)) with
  | none => rfl
  | some next =>
    have pos := (cleared valid h).1
    omega

/-- Registration permits an owner to be its own fee vault. The terms are
    immutable and the transfer would be to itself, so no caller can claim
    those fees. Third-party accruals do not repair that configuration. -/
theorem owner_is_fee_vault (scales : ∀ a, 0 < tick a) (safe : Sound tick s)
    (seen : s.book id = some x) (same : x.terms.feeVault = x.terms.owner)
    (calls : History tick rule s xs t) (who : Context n) :
    execute tick who t (.act id .claim) = none := by
  have valid := accounting scales safe calls
  obtain ⟨y, found, terms, _⟩ := valid.2.1 id x seen
  cases h : execute tick who t (.act id .claim) with
  | none => rfl
  | some result =>
    obtain ⟨a, present, owner, _, _, _, _, _, separate, _⟩ := fee_claim valid.1 h
    cases Option.some.inj (present.symm.trans found)
    exact False.elim (separate (by rw [owner, terms, same]))

theorem owner_is_bond_vault (scales : ∀ a, 0 < tick a) (safe : Sound tick s)
    (seen : s.book id = some x) (same : x.terms.bondVault = x.terms.owner)
    (calls : History tick rule s xs t) (who : Context n) (amount : Nat) :
    execute tick who t (.act id (.bond amount)) = none := by
  obtain ⟨y, found, terms, _⟩ := (accounting scales safe calls).2.1 id x seen
  cases h : execute tick who t (.act id (.bond amount)) with
  | none => rfl
  | some result =>
    obtain ⟨a, present, owner, _, separate, _⟩ := bonded h
    cases Option.some.inj (present.symm.trans found)
    exact False.elim (separate (by rw [owner, terms, same]))

end SoraSwap.OperatorExecution
