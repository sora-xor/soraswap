/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Markets

/-!
One registered PortfolioMargin market with arbitrary finite ledger accounts
and account keys. Account selection assumes successful market checks and
globally fresh new keys. Assume faithful lookup, roles, authenticated callers,
atomic execution, representable arithmetic, stable precision and no external
spending from the attributed vault balance. Quantities and basis-point values
are in units of 10⁻²⁸. The host enforces collateral precision. The market
owner can be the vault, the account holder or neither.
-/
namespace SoraSwap.MarginExecution
open Ledger Markets.Margin

variable {n m : Nat}

structure Config (n : Nat) where
  controller : Fin n
  vault : Fin n
  asset : Asset
  weight : Nat
  threshold : Nat
  tick : Nat

structure Account (n : Nat) where
  owner : Fin n
  collateral : Nat
  exposure : Nat
  approval : Nat
  healthBps : Nat
  liquidations : Nat

structure State (n m : Nat) where
  ledger : Ledger.State n
  penalty : Nat
  account : Fin m → Option (Account n)

inductive Call where
  | deposit (amount : Nat)
  | withdraw (amount : Nat)
  | approve (maximum : Nat)
  | lock (amount : Nat)
  | release (amount : Nat)
  | liquidate

structure Update (n : Nat) where
  next : Account n
  src : Fin n
  dst : Fin n
  amount : Nat

namespace Projection

def valid (c : Config n) : Prop :=
  0 < c.weight ∧ c.weight ≤ 10000 * S ∧ 0 < c.threshold ∧ c.threshold ≤ 10000 * S ∧ 0 < c.tick

def initial (l : Ledger.State n) : State n m := ⟨l, 500 * S, fun _ => none⟩

def setPenalty (c : Config n) (s : State n m) (actor : Fin n) (q : Nat) : Option (State n m) :=
  if c.controller = actor ∧ q ≤ 2000 * S then some { s with penalty := q } else none

def recalc (collateral exposure weight : Nat) : Nat :=
  if exposure = 0 then 10000 * S else
    let product := exposure * weight
    let den := product / S
    if den ≠ Pricing.up product S then
      collateral * (100000000 * S) * S / product
    else collateral * 100000000 * S / den

def refresh (c : Config n) (x : Account n) :=
  { x with healthBps := recalc x.collateral x.exposure c.weight }

def empty (actor : Fin n) : Account n := ⟨actor, 0, 0, 0, 10000 * S, 0⟩

def unchanged (x : Account n) : Update n := ⟨x, x.owner, x.owner, 0⟩

def prepare (c : Config n) (penalty : Nat) (actor : Fin n) (old : Option (Account n)) :
    Call → Option (Update n)
  | .deposit q =>
    let x := old.getD (empty actor)
    if q > 0 ∧ x.owner = actor ∧ actor ≠ c.vault then
      some ⟨refresh c { x with collateral := x.collateral + q }, actor, c.vault, q⟩
    else none
  | .withdraw q => old.bind fun x =>
    let y := refresh c { x with collateral := x.collateral - q }
    if x.owner = actor ∧ q > 0 ∧ x.collateral ≥ q ∧ y.healthBps ≥ c.threshold then
      some ⟨y, c.vault, actor, q⟩
    else none
  | .approve q => old.bind fun x =>
    if x.owner = actor ∧ q ≥ x.exposure then
      some (unchanged { x with approval := q })
    else none
  | .lock q => old.bind fun x =>
    let next := x.exposure + q
    if c.controller = actor ∧ q > 0 ∧ next ≤ x.approval then
      some (unchanged (refresh c { x with exposure := next }))
    else none
  | .release q => old.bind fun x =>
    if c.controller = actor ∧ q > 0 ∧ x.exposure ≥ q then
      some (unchanged (refresh c { x with exposure := x.exposure - q }))
    else none
  | .liquidate => old.bind fun x =>
    let q := seize x.collateral x.exposure penalty c.tick
    if x.healthBps < c.threshold then
      let y := { x with
        collateral := x.collateral - q, exposure := 0,
        healthBps := 10000 * S, liquidations := x.liquidations + 1 }
      some ⟨y, c.vault, c.controller, q⟩
    else none

def move (c : Config n) (auth : Admit n) (l : Ledger.State n) (u : Update n) :=
  if u.amount > 0 then step auth l ⟨c.asset, .transfer u.src u.dst u.amount⟩ else some l

def put (s : State n m) (id : Fin m) (x : Account n) :=
  fun j => if j = id then some x else s.account j

def execute (c : Config n) (auth : Admit n) (s : State n m) (id : Fin m)
    (actor : Fin n) (call : Call) : Option (State n m) :=
  (prepare c s.penalty actor (s.account id) call).bind fun u =>
    (move c auth s.ledger u).map fun out =>
      { s with ledger := out, account := put s id u.next }

end Projection

open Projection
variable {c : Config n} {auth : Admit n} {x : Account n} {u : Update n}
  {actor : Fin n} {id : Fin m} {s t : State n m} {call : Call} {q p : Nat}

/-- The shift used when the exposure product needs more than 28 places
    gives the same final floor as a single exact rational division. -/
theorem recalc_exact (col exp weight : Nat) : recalc col exp weight = health col exp weight := by
  unfold recalc health
  split
  · rfl
  · dsimp only
    split
    · simp only [Nat.mul_assoc]
    · rename_i exactProduct
      have eq := Classical.byContradiction (fun ne => exactProduct ne)
      have product : exp * weight / S * S = exp * weight :=
        Nat.le_antisymm (Nat.div_mul_le_self _ _) ((Pricing.ceil_iff _ _ _ (by decide : 0 < S)).mp
          (Nat.le_of_eq eq.symm))
      rw [← shift_exact (col * 100000000 * S) (exp * weight / S) S (by decide), product]

def counted (x : Option (Account n)) : Nat := (x.map Account.collateral).getD 0

def outstanding (f : Fin m → Option (Account n)) := ((List.finRange m).map (fun i => counted (f i))).sum

structure Consistent (c : Config n) (x : Account n) : Prop where
  separate : x.owner ≠ c.vault
  consent : x.exposure ≤ x.approval
  aligned : c.tick ∣ x.collateral
  current : x.healthBps = health x.collateral x.exposure c.weight

structure Sound (c : Config n) (s : State n m) : Prop where
  backed : Backed s.ledger
  penalty : s.penalty ≤ 2000 * S
  positions : ∀ i a, s.account i = some a → Consistent c a
  custody : outstanding s.account ≤ s.ledger.balance c.asset c.vault

def Aligned (c : Config n) : Call → Prop
  | .deposit q | .withdraw q => c.tick ∣ q
  | _ => True

theorem unpack (ok : execute c auth s id actor call = some t) :
    ∃ u, prepare c s.penalty actor (s.account id) call = some u ∧
      move c auth s.ledger u = some t.ledger ∧ t.account = put s id u.next ∧ t.penalty = s.penalty := by
  obtain ⟨u, prep, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨l, moved, rfl⟩ := Option.map_eq_some_iff.mp rest
  exact ⟨u, prep, moved, rfl, rfl⟩

private structure Adjusted (c : Config n) (old : Option (Account n)) (u : Update n) : Prop where
  consistent : Consistent c u.next
  owner : ∀ x, old = some x → u.next.owner = x.owner
  flow : u.next.collateral + (if c.vault = u.src then u.amount else 0) ≤
    counted old + (if c.vault = u.dst then u.amount else 0)

private theorem adjust {old : Option (Account n)} (tick : 0 < c.tick) (precision : Aligned c call)
    (prior : ∀ x, old = some x → Consistent c x)
    (ok : prepare c p actor old call = some u) : Adjusted c old u := by
  cases call with
  | deposit q =>
    let x := old.getD (empty actor)
    have base : x.exposure ≤ x.approval ∧ c.tick ∣ x.collateral ∧ counted old = x.collateral := by
      cases old with
      | none => simp [x, empty, counted]
      | some y => exact ⟨(prior y rfl).consent, (prior y rfl).aligned, rfl⟩
    simp only [prepare] at ok
    split at ok
    · rename_i guard
      cases ok
      obtain ⟨_, holder, separate⟩ := guard
      refine ⟨⟨fun eq => separate (holder.symm.trans eq), base.1, Nat.dvd_add base.2.1 precision,
        recalc_exact _ _ _⟩, ?_, ?_⟩
      · intro a found
        simp [found, refresh]
      · simp [refresh, Ne.symm separate, base.2.2, x]
    · contradiction
  | withdraw q =>
    rw [prepare] at ok
    obtain ⟨a, rfl, paid⟩ := Option.bind_eq_some_iff.mp ok
    have safe := prior a rfl
    dsimp only at paid
    split at paid
    · rename_i guard
      cases paid
      refine ⟨⟨safe.separate, safe.consent, Nat.dvd_sub safe.aligned precision, recalc_exact _ _ _⟩, ?_, ?_⟩
      · simp [refresh]
      · simp [refresh, counted, Nat.sub_add_cancel guard.2.2.1]
    · contradiction
  | approve q =>
    rw [prepare] at ok
    obtain ⟨a, rfl, changed⟩ := Option.bind_eq_some_iff.mp ok
    have safe := prior a rfl
    split at changed
    · rename_i guard
      cases changed
      refine ⟨⟨safe.separate, guard.2, safe.aligned, safe.current⟩, ?_, ?_⟩ <;>
        simp [unchanged, counted] <;> exact Nat.le_refl _
    · contradiction
  | lock q =>
    rw [prepare] at ok
    obtain ⟨a, rfl, changed⟩ := Option.bind_eq_some_iff.mp ok
    have safe := prior a rfl
    dsimp only at changed
    split at changed
    · rename_i guard
      cases changed
      refine ⟨⟨safe.separate, guard.2.2, safe.aligned, recalc_exact _ _ _⟩, ?_, ?_⟩ <;>
        simp [refresh, unchanged, counted] <;> exact Nat.le_refl _
    · contradiction
  | release q =>
    rw [prepare] at ok
    obtain ⟨a, rfl, changed⟩ := Option.bind_eq_some_iff.mp ok
    have safe := prior a rfl
    split at changed
    · cases changed
      refine ⟨⟨safe.separate, Nat.le_trans (Nat.sub_le _ _) safe.consent, safe.aligned,
        recalc_exact _ _ _⟩, ?_, ?_⟩ <;> simp [refresh, unchanged, counted] <;> exact Nat.le_refl _
    · contradiction
  | liquidate =>
    rw [prepare] at ok
    obtain ⟨a, rfl, moved⟩ := Option.bind_eq_some_iff.mp ok
    have cap := liquidation a.collateral a.exposure p c.tick (prior a rfl).aligned tick
    split at moved
    · cases moved
      refine ⟨⟨(prior a rfl).separate, Nat.zero_le _, cap.2.2.2.1, by simp [health]⟩, ?_, ?_⟩
      · simp
      · simp [counted, cap.2.1]
    · contradiction

/-- Ledger effects include transfers back to the source itself. -/
theorem payment {l out : Ledger.State n} (ok : move c auth l u = some out) :
    (Backed l → Backed out) ∧ out.supply = l.supply ∧
    (∀ i, out.balance c.asset i + (if i = u.src then u.amount else 0) =
      l.balance c.asset i + (if i = u.dst then u.amount else 0)) ∧
    (∀ coin, coin ≠ c.asset → out.balance coin = l.balance coin) := by
  unfold move at ok
  split at ok
  · refine ⟨Ledger.preserves ok, ?_, fun i => ((exact_step ok).2.1 i).2, fun coin h => (frame ok coin h).2.2⟩
    funext coin
    by_cases same : coin = c.asset
    · simpa [same, issued, destroyed] using (exact_step ok).2.2
    · exact (frame ok coin same).2.1
  · rename_i zero
    have z : u.amount = 0 := by omega
    cases ok
    simp [z]

theorem started (c : Config n) (m : Nat) (l : Ledger.State n) (backed : Backed l) :
    Sound c (initial (m := m) l) := by
  have zero (xs : List (Fin m)) : (xs.map (fun _ => 0 : Fin m → Nat)).sum = 0 := by
    induction xs <;> simp_all
  refine ⟨backed, by change 500 * S ≤ 2000 * S; decide, ?_, ?_⟩
  · intro i a h
    contradiction
  · simp [initial, outstanding, counted, zero]

def Owners (s t : State n m) := ∀ i x, s.account i = some x →
  ∃ y, t.account i = some y ∧ y.owner = x.owner

/-- The sum of all account collateral remains covered by the vault. If
    the market owner is the vault, a seizure only retires an obligation. -/
theorem preserves (cfg : valid c) (safe : Sound c s) (aligned : Aligned c call)
    (ok : execute c auth s id actor call = some t) :
    Sound c t ∧ t.ledger.supply = s.ledger.supply ∧ Owners s t ∧
    ∀ j, j ≠ id → t.account j = s.account j := by
  obtain ⟨u, prep, moved, records, penalty⟩ := unpack ok
  have change := adjust cfg.2.2.2.2 aligned (safe.positions id) prep
  obtain ⟨backed, supply, exactPay, _⟩ := payment moved
  have here : t.account id = some u.next := by simp [records, put]
  have other (j) (away : j ≠ id) : t.account j = s.account j := by simp [records, put, away]
  refine ⟨⟨backed safe.backed, penalty ▸ safe.penalty, ?_, ?_⟩, supply, ?_, other⟩
  · intro i a found
    by_cases same : i = id
    · subst i
      cases Option.some.inj (found.symm.trans here)
      exact change.consistent
    · exact safe.positions i a ((other i same).symm.trans found)
  · have sums := Ledger.sum_change (fun j => counted (t.account j)) (fun j => counted (s.account j))
      id (fun j away => by rw [other j away]) _ (List.nodup_finRange m) (List.mem_finRange id)
    change outstanding t.account + counted (s.account id) =
      outstanding s.account + counted (t.account id) at sums
    rw [here, show counted (some u.next) = u.next.collateral from rfl] at sums
    have base := safe.custody
    have net := change.flow
    have paid := exactPay c.vault
    omega
  · intro i x old
    by_cases same : i = id
    · subst i
      exact ⟨u.next, here, change.owner _ old⟩
    · exact ⟨x, (other i same).trans old, rfl⟩

def applyCall (c : Config n) (auth : Admit n) (s : State n m) (id : Fin m)
    (actor : Fin n) (call : Call) :=
  (execute c auth s id actor call).getD s

/-- The account edits, including exposure clearing and counter changes,
    cannot commit on a failed ledger operation. -/
theorem rollback (prep : prepare c s.penalty actor (s.account id) call = some u)
    (deny : move c auth s.ledger u = none) :
    execute c auth s id actor call = none ∧ applyCall c auth s id actor call = s := by
  simp [applyCall, execute, prep, deny]

theorem penalty_change (ok : setPenalty c s actor q = some t) :
    c.controller = actor ∧ q ≤ 2000 * S ∧ t = { s with penalty := q } := by
  unfold setPenalty at ok
  split at ok
  · rename_i guard
    exact ⟨guard.1, guard.2, (Option.some.inj ok).symm⟩
  · contradiction

/-- Admission checks apply to successful transfers. Attempts that fail
    allow the next instruction to use the original ledger and book. -/
inductive History (c : Config n) (s : State n m) : State n m → Prop where
  | start : History c s s
  | next {t : State n m} (prior : History c s t) (auth : Admit n)
      (id : Fin m) (actor : Fin n) (call : Call)
      (precise : ∀ out, execute c auth t id actor call = some out → Aligned c call) :
      History c s (applyCall c auth t id actor call)
  | reprice {t : State n m} (prior : History c s t) (actor : Fin n) (q : Nat) :
      History c s ((setPenalty c t actor q).getD t)

theorem accounting (cfg : valid c) (safe : Sound c s) (calls : History c s t) :
    Sound c t ∧ t.ledger.supply = s.ledger.supply ∧ Owners s t := by
  induction calls with
  | start => exact ⟨safe, rfl, fun i a h => ⟨a,h,rfl⟩⟩
  | @next t _ policy key who input precise ih =>
    unfold applyCall
    cases h : execute c policy t key who input with
    | none => exact ih
    | some out =>
      obtain ⟨ok, supply, owners, _⟩ := preserves cfg ih.1 (precise _ h) h
      refine ⟨ok, supply.trans ih.2.1, ?_⟩
      intro i a found
      obtain ⟨b, seen, same⟩ := ih.2.2 i a found
      obtain ⟨d, present, unchangedOwner⟩ := owners i b seen
      exact ⟨d, present, unchangedOwner.trans same⟩
  | @reprice t _ who q ih =>
    cases h : setPenalty c t who q with
    | none => exact ih
    | some out =>
      obtain ⟨_, cap, rfl⟩ := penalty_change h
      exact ⟨⟨ih.1.backed, cap, ih.1.positions, ih.1.custody⟩, ih.2⟩

/-- The market bounds have a consequence beyond the general seizure cap:
    the health guard is unreachable at or above full coverage. -/
theorem underwater {col exp : Nat} (cfg : valid c) (bad : health col exp c.weight < c.threshold) :
    col < exp := by
  obtain ⟨weight, wlimit, _, limit, _⟩ := cfg
  by_cases zero : exp = 0
  · rw [health, ite_eq_left zero] at bad
    exact False.elim (Nat.not_le_of_lt bad limit)
  rw [health, ite_eq_right zero] at bad
  have positive := Nat.mul_pos (Nat.pos_of_ne_zero zero) weight
  have tooLittle : col * 100000000 * S * S < c.threshold * (exp * c.weight) :=
    Nat.lt_of_not_le fun plenty => (Nat.not_le_of_lt bad) ((Nat.le_div_iff_mul_le positive).mpr plenty)
  have bound := Nat.mul_le_mul limit (Nat.mul_le_mul_left exp wlimit)
  have regroup : (10000 * S) * (exp * (10000 * S)) = exp * 100000000 * S * S := by
    rw [show (100000000 : Nat) = 10000 * 10000 from rfl]
    ac_rfl
  rw [regroup] at bound
  apply Nat.lt_of_not_le
  intro enough
  exact (Nat.not_le_of_lt tooLittle) (Nat.le_trans bound
    (Nat.mul_le_mul_right S (Nat.mul_le_mul_right S (Nat.mul_le_mul_right _ enough))))

/-- A nonnegative penalty and a collateral balance on the asset grid
    force the liquidation cap to bind, including for zero collateral. -/
theorem full_seizure (cfg : valid c) (safe : Consistent c x)
    (bad : x.healthBps < c.threshold) (penalty : Nat) :
    seize x.collateral x.exposure penalty c.tick = x.collateral := by
  rw [safe.current] at bad
  have debt := underwater cfg bad
  have enough := Nat.mul_le_mul (Nat.le_of_lt debt) (Nat.le_add_right (10000 * S) penalty)
  obtain ⟨units, exactAmount⟩ := safe.aligned
  rw [Nat.mul_comm] at exactAmount
  unfold seize Pricing.down
  apply Nat.min_eq_left
  rw [exactAmount]
  apply Nat.mul_le_mul_right
  rw [Nat.le_div_iff_mul_le (Nat.mul_pos cfg.2.2.2.2 (by decide)), ← Nat.mul_assoc, ← exactAmount]
  exact enough

theorem liquidated (cfg : valid c) (safe : Sound c s)
    (ok : execute c auth s id actor .liquidate = some t) :
    ∃ x, s.account id = some x ∧ x.healthBps < c.threshold ∧ x.collateral < x.exposure ∧
      seize x.collateral x.exposure s.penalty c.tick = x.collateral ∧
      t.account id = some { x with
        collateral := 0, exposure := 0, healthBps := 10000 * S, liquidations := x.liquidations + 1 } ∧
      (if x.collateral > 0 then
        step auth s.ledger ⟨c.asset, .transfer c.vault c.controller x.collateral⟩
       else some s.ledger) = some t.ledger := by
  obtain ⟨u, prep, moved, records, _⟩ := unpack ok
  rw [prepare] at prep
  obtain ⟨a, found, changed⟩ := Option.bind_eq_some_iff.mp prep
  split at changed
  · rename_i bad
    cases changed
    have consistent := safe.positions _ _ found
    have debt := underwater cfg (consistent.current ▸ bad)
    have full := full_seizure cfg consistent bad s.penalty
    refine ⟨a, found, bad, debt, full, ?_, ?_⟩
    · simp [records, put, full]
    · simpa only [move, full] using moved
  · contradiction

theorem no_repeat (cfg : valid c) (safe : Sound c s)
    (ok : execute c auth s id actor .liquidate = some t) (who : Fin n) (policy : Admit n) :
    execute c policy t id who .liquidate = none := by
  obtain ⟨a, _, _, _, _, updated, _⟩ := liquidated cfg safe ok
  simp [execute, prepare, updated, Nat.not_lt_of_le cfg.2.2.2.1]

theorem vault_is_controller (cfg : valid c) (safe : Sound c s) (same : c.vault = c.controller)
    (ok : execute c auth s id actor .liquidate = some t) :
    t.ledger.balance c.asset = s.ledger.balance c.asset := by
  obtain ⟨a, _, _, _, _, _, moved⟩ := liquidated cfg safe ok
  split at moved
  · rw [same] at moved
    exact (Ledger.self_transfer moved).1
  · rw [← Option.some.inj moved]

/-- A new account records the payer. Adding to one requires the same owner. -/
theorem deposit (ok : execute c auth s id actor (.deposit q) = some t) :
    let a := (s.account id).getD (empty actor)
    q > 0 ∧ a.owner = actor ∧ actor ≠ c.vault ∧
    t.account id = some (refresh c { a with collateral := a.collateral + q }) ∧
    step auth s.ledger ⟨c.asset, .transfer actor c.vault q⟩ = some t.ledger := by
  obtain ⟨u, prep, moved, records, _⟩ := unpack ok
  simp only [prepare] at prep
  split at prep
  · rename_i guard
    cases prep
    exact ⟨guard.1, guard.2.1, guard.2.2, by simp [records, put], by simpa [move, guard.1] using moved⟩
  · contradiction

/-- The withdrawal threshold applies to remaining collateral, even if
    the requested transfer would otherwise be accepted by the ledger. -/
theorem withdrawn (cfg : valid c) (ok : execute c auth s id actor (.withdraw q) = some t) :
    ∃ a, s.account id = some a ∧ a.owner = actor ∧ q > 0 ∧ q ≤ a.collateral ∧
      t.account id = some (refresh c { a with collateral := a.collateral - q }) ∧
      (0 < a.exposure → c.threshold * (a.exposure * c.weight) + q * 100000000 * S * S ≤
        a.collateral * 100000000 * S * S) ∧
      step auth s.ledger ⟨c.asset, .transfer c.vault actor q⟩ = some t.ledger := by
  obtain ⟨u, prep, moved, records, _⟩ := unpack ok
  rw [prepare] at prep
  obtain ⟨a, found, paid⟩ := Option.bind_eq_some_iff.mp prep
  dsimp only at paid
  split at paid
  · rename_i guard
    cases paid
    obtain ⟨holder, positive, funded, safe⟩ := guard
    refine ⟨a, found, holder, positive, funded, by simp [records, put], ?_, ?_⟩
    · intro exposed
      apply (withdrawal _ _ _ _ _ exposed cfg.1 funded).mp
      simpa [refresh, recalc_exact] using safe
    · simpa [move, positive] using moved
  · contradiction

theorem approved (ok : execute c auth s id actor (.approve q) = some t) :
    ∃ a, s.account id = some a ∧ a.owner = actor ∧ a.exposure ≤ q ∧
      t.account id = some { a with approval := q } ∧ t.ledger = s.ledger := by
  obtain ⟨u, prep, moved, records, _⟩ := unpack ok
  rw [prepare] at prep
  obtain ⟨a, found, changed⟩ := Option.bind_eq_some_iff.mp prep
  split at changed
  · rename_i guard
    cases changed
    exact ⟨a, found, guard.1, guard.2, by simp [records, put, unchanged], (Option.some.inj moved).symm⟩
  · contradiction

theorem locked (ok : execute c auth s id actor (.lock q) = some t) :
    ∃ a, s.account id = some a ∧ c.controller = actor ∧ 0 < q ∧
      a.exposure + q ≤ a.approval ∧
      t.account id = some (refresh c { a with exposure := a.exposure + q }) ∧ t.ledger = s.ledger := by
  obtain ⟨u, prep, moved, records, _⟩ := unpack ok
  rw [prepare] at prep
  obtain ⟨a, found, changed⟩ := Option.bind_eq_some_iff.mp prep
  dsimp only at changed
  split at changed
  · rename_i guard
    cases changed
    exact ⟨a, found, guard.1, guard.2.1, guard.2.2, by simp [records, put, unchanged], (Option.some.inj moved).symm⟩
  · contradiction

theorem released (ok : execute c auth s id actor (.release q) = some t) :
    ∃ a, s.account id = some a ∧ c.controller = actor ∧ 0 < q ∧ q ≤ a.exposure ∧
      t.account id = some (refresh c { a with exposure := a.exposure - q }) ∧ t.ledger = s.ledger := by
  obtain ⟨u, prep, moved, records, _⟩ := unpack ok
  rw [prepare] at prep
  obtain ⟨a, found, changed⟩ := Option.bind_eq_some_iff.mp prep
  split at changed
  · rename_i guard
    cases changed
    exact ⟨a, found, guard.1, guard.2.1, guard.2.2, by simp [records, put, unchanged], (Option.some.inj moved).symm⟩
  · contradiction

end SoraSwap.MarginExecution
