/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ActivePositions
import SoraSwap.AssetTrace

/-!
An admitted manual or native PerpsEngine scan of a single market. The
position snapshots and funding index are taken after any accrual. Only
liquidations affect the financial state. A queue or recovery cannot affect
a later decision because the scan never visits an ID twice. The custody
and active index changes share one commit boundary.
-/
namespace SoraSwap.LiquidationPass

open ActivePositions ActivePositions.Projection PerpsFunding
open Liquidation.Projection (process payments)
open PerpsFunding.Projection (release)

variable {n : Nat}

structure Terms (n : Nat) where
  asset : Ledger.Asset
  vault : Fin n
  keeper : Fin n
  owner : Nat → Fin n
  position : Nat → Position
  status : Nat → Nat
  queued : Nat → Nat
  now : Nat
  mark : Nat
  bps : Nat
  index : Int
  native : Bool
  fee : Nat

structure Funds where
  pool : Reserves.Pool
  interest : Nat
  owed : Nat
  totalOwed : Nat

structure Receipt where
  id : Nat
  result : Liquidation.Result

structure Plan where
  funds : Funds
  rows : List Receipt

namespace Projection

def action (m : Terms n) :=
  decision m.position m.status m.queued m.now m.mark m.bps m.index

def candidateResult (m : Terms n) (s : Funds) (i : Nat) :=
  process s.pool (m.position i) m.mark m.index m.bps (m.status i) (m.queued i)
    m.now m.native m.fee

def advance (s : Funds) (p : Position) (r : Liquidation.Result) : Funds :=
  let interest := s.interest - p.size.natAbs
  let owed := s.owed - p.owed + r.owed
  ⟨release r.pool (interest == 0) owed, interest, owed, s.totalOwed - p.owed + r.owed⟩

def plan (m : Terms n) (s : Funds) : List Nat → Plan
  | [] => ⟨s, []⟩
  | i :: ids =>
    match candidateResult m s i with
    | none => plan m s ids
    | some r =>
      let tail := plan m (advance s (m.position i) r) ids
      ⟨tail.funds, ⟨i, r⟩ :: tail.rows⟩

def journal (m : Terms n) (rows : List Receipt) :=
  rows.flatMap fun row =>
    payments m.asset m.vault m.keeper (m.owner row.id) row.result

def selected (m : Terms n) (b : Table) (limit : Nat) (s : Funds) :=
  plan m s (scan b limit).ids

end Projection
open Projection

variable {m : Terms n} {s : Funds} {ids : List Nat} {i limit : Nat}
  {b : Table} {r : Liquidation.Result} {rows : List Receipt}

private theorem closed_iff (m : Terms n) (s : Funds) (i : Nat) :
    (∃ r, candidateResult m s i = some r) ↔ action m i = 3 := by
  simp only [candidateResult, process, action, decision]
  split <;> simp_all

theorem identities (m : Terms n) (s : Funds) (ids : List Nat) :
    (plan m s ids).rows.map Receipt.id = ids.filter (fun i => action m i == 3) := by
  induction ids generalizing s with
  | nil => rfl
  | cons i ids ih =>
    cases h : candidateResult m s i with
    | none =>
      have skip : action m i ≠ 3 := fun done => by
        obtain ⟨r, eq⟩ := (closed_iff m s i).mpr done
        simp [h] at eq
      simp [plan, h, ih, skip]
    | some r =>
      have exit := (closed_iff m s i).mp ⟨r, h⟩
      simp [plan, h, ih, exit]

/-- The ordered payout rows (including zero-cash closes) agree exactly
    with active-index removals, even when an earlier removal moved a slot. -/
theorem removals (d : Dense b) (cap : limit ≤ 4) (m : Terms n) (s : Funds) :
    let after := pass (action m) b limit
    let closed := (selected m b limit s).rows.map Receipt.id
    Dense after ∧ closed.Nodup ∧ after.count + closed.length = b.count ∧
    (∀ i, Live after i ↔ Live b i ∧ i ∉ closed) := by
  obtain ⟨dense, count, live, _⟩ := pass_correct d cap (action m)
  dsimp only [selected]
  rw [identities]
  refine ⟨dense, (scan_nodup d cap).filter _, count, fun i => ?_⟩
  rw [live]
  by_cases hi : i ∈ (scan b limit).ids <;> simp [hi]

def amount (row : Receipt) := row.result.keeper + row.result.residual

def sumIds (m : Terms n) (ids : List Nat) (f : Position → Nat) :=
  (ids.map fun i => f (m.position i)).sum

/-- Sufficient coverage for the candidates, without enumerating other
    outstanding positions or other markets. -/
structure Covered (m : Terms n) (s : Funds) (ids : List Nat) : Prop where
  safe : Reserves.Backed s.pool
  locked : sumIds m ids Position.margin ≤ s.pool.reserved
  openSize : sumIds m ids (fun p => p.size.natAbs) ≤ s.interest
  claims : sumIds m ids Position.owed ≤ s.owed
  global : s.owed ≤ s.totalOwed

/-- A funding settlement may write an intermediate receipt before
    keep_unpaid_funding_owed replaces it with the final claim. -/
theorem replace_twice {old total : Nat} (enough : old ≤ total) (mid final : Nat) :
    mid ≤ total - old + mid ∧
    total - old + mid + old = total + mid ∧
    total - old + mid - mid + final = total - old + final := by omega

/-- Each closed position has its own budget at the time of processing.
    An underwater owner may receive zero while the keeper is paid. -/
def WithinBudget (m : Terms n) (row : Receipt) :=
  let p := m.position row.id
  let target := Liquidation.target p m.mark m.index
  row.result.residual + row.result.owed ≤ target - row.result.keeper ∧
  amount row + row.result.owed ≤ max target row.result.keeper ∧
  (m.native = true → row.result.keeper = 0) ∧
  ∃ current, Reserves.Backed current.pool ∧ p.margin ≤ current.pool.reserved ∧
    candidateResult m current row.id = some row.result

structure Accounted (m : Terms n) (s : Funds) (out : Plan) : Prop where
  safe : Reserves.Backed out.funds.pool
  cash : out.funds.pool.cash + (out.rows.map amount).sum = s.pool.cash
  margin : out.funds.pool.reserved + sumIds m (out.rows.map Receipt.id) Position.margin =
    s.pool.reserved
  interest : out.funds.interest +
    sumIds m (out.rows.map Receipt.id) (fun p => p.size.natAbs) = s.interest
  debt : out.funds.owed + sumIds m (out.rows.map Receipt.id) Position.owed =
    s.owed + (out.rows.map fun row => row.result.owed).sum
  global : out.funds.owed ≤ out.funds.totalOwed
  otherDebt : out.funds.totalOwed - out.funds.owed = s.totalOwed - s.owed
  otherPots : out.funds.pool.earmarked - out.funds.pool.selected =
    s.pool.earmarked - s.pool.selected
  budgets : ∀ row ∈ out.rows, WithinBudget m row

private theorem headroom (h : Covered m s (i :: ids)) :
    (m.position i).margin + sumIds m ids Position.margin ≤ s.pool.reserved ∧
    (m.position i).size.natAbs + sumIds m ids (fun p => p.size.natAbs) ≤ s.interest ∧
    (m.position i).owed + sumIds m ids Position.owed ≤ s.owed := by
  simpa [sumIds] using And.intro h.locked (And.intro h.openSize h.claims)

theorem accounted (h : Covered m s ids) : Accounted m s (plan m s ids) := by
  induction ids generalizing s with
  | nil =>
    refine ⟨h.safe, ?_, ?_, ?_, ?_, h.global, rfl, rfl, ?_⟩ <;> simp [plan, sumIds]
  | cons i ids ih =>
    obtain ⟨locked, size, claims⟩ := headroom h
    have global := h.global
    cases ok : candidateResult m s i with
    | none =>
      simp only [plan, ok]
      exact ih ⟨h.safe, by omega, by omega, by omega, global⟩
    | some r =>
      let next := advance s (m.position i) r
      have enough : (m.position i).margin ≤ s.pool.reserved := by omega
      obtain ⟨reward, owner, combined, _, backed, paid, freed, pots⟩ :=
        Liquidation.budget h.safe enough ok
      obtain ⟨safe, cash, reserve, other, _⟩ :=
        release_safe backed (next.interest == 0) next.owed
      change Reserves.Backed next.pool at safe
      change next.pool.cash = r.pool.cash at cash
      change next.pool.reserved = r.pool.reserved at reserve
      change next.pool.earmarked - next.pool.selected = _ at other
      have openEq : next.interest = s.interest - (m.position i).size.natAbs := rfl
      have owedEq : next.owed = s.owed - (m.position i).owed + r.owed := rfl
      have totalEq : next.totalOwed = s.totalOwed - (m.position i).owed + r.owed := rfl
      have tail := ih (s := next) ⟨safe, by omega, by omega, by omega, by omega⟩
      obtain ⟨valid, funds, frozen, interest, debt, bound, across, rest, budgets⟩ := tail
      simp only [plan, ok]
      change Accounted m s ⟨(plan m next ids).funds, ⟨i, r⟩ :: (plan m next ids).rows⟩
      refine ⟨valid, ?_, ?_, ?_, ?_, bound, across.trans ?_, rest.trans (other.trans pots), ?_⟩
      · change (plan m next ids).funds.pool.cash +
          (r.keeper + r.residual + ((plan m next ids).rows.map amount).sum) = _
        omega
      · simp only [List.map_cons, sumIds, List.sum_cons] at frozen ⊢
        omega
      · simp only [List.map_cons, sumIds, List.sum_cons] at interest ⊢
        omega
      · simp only [List.map_cons, sumIds, List.sum_cons] at debt ⊢
        omega
      · omega
      · intro row mem
        rcases List.mem_cons.mp mem with eq | later
        · subst row
          exact ⟨owner, combined, fun native => by simp [reward, native], s, h.safe, enough, ok⟩
        · exact budgets row later

variable {auth : Ledger.Admit n} {l u : Ledger.State n}

def credit (m : Terms n) (i : Fin n) (row : Receipt) :=
  (if i = m.keeper then row.result.keeper * 10^28 else 0) +
  (if i = m.owner row.id then row.result.residual * 10^28 else 0)

def Separate (m : Terms n) (rows : List Receipt) :=
  ∀ row ∈ rows, (row.result.keeper > 0 → m.vault ≠ m.keeper) ∧
    (row.result.residual > 0 → m.vault ≠ m.owner row.id)

/-- Physical credits aggregate across positions and roles. No assumption
    that a keeper, or two owners, have distinct account IDs. -/
theorem cashflow (sep : Separate m rows)
    (ran : Ledger.run auth l (journal m rows) = some u) :
    u.balance m.asset m.vault + (rows.map amount).sum * 10^28 = l.balance m.asset m.vault ∧
    (∀ i, i ≠ m.vault → u.balance m.asset i =
      l.balance m.asset i + (rows.map (credit m i)).sum) ∧
    (∀ a, a ≠ m.asset → u.balance a = l.balance a) ∧ u.supply = l.supply := by
  induction rows generalizing l with
  | nil =>
    simp [journal, Ledger.run] at ran
    simp [ran]
  | cons row rows ih =>
    obtain ⟨first, tail⟩ := List.forall_mem_cons.mp sep
    obtain ⟨v, paid, later⟩ := Liquidation.two_batches
      (xs := payments m.asset m.vault m.keeper (m.owner row.id) row.result)
      (ys := journal m rows) ran
    obtain ⟨debit, grant, frame, supply⟩ :=
      Liquidation.cashflow row.result first.1 first.2 paid
    obtain ⟨spent, grants, frames, supplies⟩ := ih tail later
    refine ⟨?_, fun i away => ?_, fun a diff => (frames a diff).trans (frame a diff),
      supplies.trans supply⟩
    · rw [List.map_cons, List.sum_cons, Nat.add_mul, Nat.add_comm (amount row * _),
        ← Nat.add_assoc, spent, amount, debit]
    · rw [grants i away, grant i away, List.map_cons, List.sum_cons, Nat.add_assoc]
      rfl

private theorem count_bound (m : Terms n) (rows : List Receipt)
    (zero : m.native = true → ∀ row ∈ rows, row.result.keeper = 0) :
    (journal m rows).length ≤ rows.length * (if m.native then 1 else 2) := by
  induction rows with
  | nil => simp [journal]
  | cons row rows ih =>
    have later := ih (fun h r mem => zero h r (List.mem_cons_of_mem _ mem))
    have head := fun h => zero h row (List.mem_cons_self ..)
    unfold journal at *
    cases hn : m.native
    · simp only [hn, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.length_append,
        List.length_cons, payments, send] at later ⊢
      split <;> split <;> simp only [List.length_cons, List.length_nil] <;> omega
    · simp only [hn, ↓reduceIte, List.flatMap_cons, List.length_append, List.length_cons,
        payments, head hn, send, Nat.lt_irrefl, List.length_nil] at later ⊢
      split <;> simp only [List.length_cons, List.length_nil] <;> omega

theorem bounded (cap : limit ≤ 4) (h : Covered m s (scan b limit).ids) :
    let out := selected m b limit s
    out.rows.length ≤ min limit b.count ∧
    (journal m out.rows).length ≤ (if m.native then 4 else 8) := by
  have size : (selected m b limit s).rows.length ≤ min limit b.count := by
    rw [← scan_size b cap, ← List.length_map (f := Receipt.id), selected, identities]
    exact List.length_filter_le ..
  have bound := count_bound m (selected m b limit s).rows
    (fun hn row mem => ((accounted h).budgets row mem).2.2.1 hn)
  refine ⟨size, ?_⟩
  cases hn : m.native <;> simp [hn] at bound ⊢ <;> omega

/-- Reconcile the last balance with the last funding release, including
    an empty scan or a pass that only queues and recovers positions. -/
theorem reconcile (h : Covered m s ids)
    (cash : l.balance m.asset m.vault = s.pool.cash * 10^28)
    (sep : Separate m (plan m s ids).rows)
    (ran : Ledger.run auth l (journal m (plan m s ids).rows) = some u) :
    let out := plan m s ids
    Accounted m s out ∧ u.balance m.asset m.vault = out.funds.pool.cash * 10^28 ∧
    (∀ i, i ≠ m.vault → u.balance m.asset i =
      l.balance m.asset i + (out.rows.map (credit m i)).sum) ∧
    (∀ a, a ≠ m.asset → u.balance a = l.balance a) ∧ u.supply = l.supply := by
  have valid := accounted h
  obtain ⟨paid, credits, frame, supply⟩ := cashflow sep ran
  rw [cash, ← valid.cash, Nat.add_mul] at paid
  exact ⟨valid, Nat.add_right_cancel paid, credits, frame, supply⟩

/-- Every leg is a positive transfer from custody to the appropriate role
    of a specific liquidation, with no synthetic transfers for zero legs. -/
theorem leg {op : Ledger.Op n} (mem : op ∈ journal m rows) :
    ∃ row ∈ rows, ∃ dst q, 0 < q ∧
      (dst = m.keeper ∧ q = row.result.keeper ∨
       dst = m.owner row.id ∧ q = row.result.residual) ∧
      op = ⟨m.asset, .transfer m.vault dst (q * 10^28)⟩ := by
  obtain ⟨row, hit, part⟩ := List.mem_flatMap.mp mem
  refine ⟨row, hit, ?_⟩
  rcases List.mem_append.mp part with left | right
  · unfold send at left
    split at left
    · exact ⟨_, _, by assumption, Or.inl ⟨rfl, rfl⟩, List.mem_singleton.mp left⟩
    · contradiction
  · unfold send at right
    split at right
    · exact ⟨_, _, by assumption, Or.inr ⟨rfl, rfl⟩, List.mem_singleton.mp right⟩
    · contradiction

private theorem debit_total (m : Terms n) (rows : List Receipt) :
    ((journal m rows).map fun op => Ledger.debit m.vault op.action).sum =
      (rows.map amount).sum * 10^28 := by
  induction rows with
  | nil => simp [journal]
  | cons row rows ih =>
    unfold journal at ih ⊢
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons, Nat.add_mul]
    suffices ∀ (dst : Fin n) q,
        ((send m.asset m.vault dst q).map fun op => Ledger.debit m.vault op.action).sum =
          q * 10^28 by
      rw [payments, List.map_append, List.sum_append, this, this, amount, Nat.add_mul]
    intro dst q
    cases q <;> simp [send, Ledger.debit]

private theorem run_if_funded {ops : List (Ledger.Op n)} {asset : Ledger.Asset} {vault : Fin n}
    (transfer : ∀ op ∈ ops, ∃ dst q, 0 < q ∧
      op = ⟨asset, .transfer vault dst q⟩)
    (registered : l.policy asset ≠ .absent)
    (enough : (ops.map fun op => Ledger.debit vault op.action).sum ≤ l.balance asset vault)
    (grant : ∀ v op, op ∈ ops → auth v op = true) :
    ∃ u, Ledger.run auth l ops = some u := by
  induction ops generalizing l with
  | nil => exact ⟨l, rfl⟩
  | cons op ops ih =>
    obtain ⟨dst, q, pos, rfl⟩ := transfer op (List.mem_cons_self ..)
    rw [List.map_cons, List.sum_cons] at enough
    rw [show Ledger.debit vault (.transfer vault dst q) = q by simp [Ledger.debit]] at enough
    have funds : q ≤ l.balance asset vault := Nat.le_trans (Nat.le_add_right ..) enough
    have approved := grant l _ (List.mem_cons_self ..)
    have ready : ∃ v, Ledger.step auth l ⟨asset, .transfer vault dst q⟩ = some v := by
      simp [Ledger.step, Ledger.allowed, approved, registered, pos, funds]
    obtain ⟨v, step⟩ := ready
    have paid := ((Ledger.exact_step step).2.1 vault).2
    simp only [Ledger.debit, ↓reduceIte] at paid
    obtain ⟨u, rest⟩ := ih (l := v)
      (fun o h => transfer o (List.mem_cons_of_mem _ h))
      (by rwa [Ledger.transfer_policy step]) (by omega)
      (fun w o h => grant w o (List.mem_cons_of_mem _ h))
    exact ⟨u, by simp [Ledger.run, step, rest]⟩

/-- The internal cash invariant suffices to fund every prefix. Authorization
    and asset registration remain separate host obligations. -/
theorem funded (h : Covered m s ids) (registered : l.policy m.asset ≠ .absent)
    (cash : l.balance m.asset m.vault = s.pool.cash * 10^28)
    (grant : ∀ v op, op ∈ journal m (plan m s ids).rows → auth v op = true) :
    ∃ u, Ledger.run auth l (journal m (plan m s ids).rows) = some u := by
  apply run_if_funded (vault := m.vault) _ registered _ grant
  · intro op mem
    obtain ⟨_, _, dst, q, pos, _, eq⟩ := leg mem
    exact ⟨dst, q * 10^28, Nat.mul_pos pos (by decide), eq⟩
  · rw [debit_total, cash, ← (accounted h).cash]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)

/-- Project the host transaction onto the active table, funding accounts
    and principal ledger. Admission guards precede the modeled transaction. -/
structure View (n : Nat) where
  book : Table
  funds : Funds
  ledger : Ledger.State n

def operations (m : Terms n) (v : View n) (limit : Nat) :=
  journal m (selected m v.book limit v.funds).rows

def execute (m : Terms n) (v : View n) (limit : Nat) (auth : Ledger.Admit n) : View n :=
  match Ledger.run auth v.ledger (operations m v limit) with
  | none => v
  | some out => ⟨pass (action m) v.book limit, (selected m v.book limit v.funds).funds, out⟩

variable {v : View n}

theorem rollback {before after : List (Ledger.Op n)} {op : Ledger.Op n}
    (order : operations m v limit = before ++ op :: after)
    (prior : Ledger.run auth v.ledger before = some u)
    (failure : Ledger.step auth u op = none) :
    execute m v limit auth = v ∧ Ledger.run auth v.ledger (operations m v limit) = none := by
  have failed : Ledger.run auth v.ledger (operations m v limit) = none := by
    rw [order]
    cases h : Ledger.run auth v.ledger (before ++ op :: after) with
    | none => rfl
    | some out =>
      obtain ⟨t, ok, rest⟩ := Liquidation.two_batches (xs := before) (ys := op :: after) h
      rw [prior] at ok
      cases ok
      simp [Ledger.run, failure] at rest
  exact ⟨by simp [execute, failed], failed⟩

open AssetAccess (Entry Reach approved origins)
open AssetTrace (Mapped Invocation Event)

def name (native : Bool) :=
  if native then "perps.perps_engine.native_lifecycle_tick" else
    "perps.perps_engine.run_liquidation_pass"

abbrev Roots (names : List String) := name true ∈ names ∧ name false ∈ names

def Bound (entries : List Entry) (e : Entry) (native : Bool) :=
  e ∈ entries ∧ e.name = name native ∧ Reach e.plan .transfer ∧ e.role = .assetOps

def call (e : Entry) (m : Terms n) (v : View n) (limit : Nat) (auth : Ledger.Admit n) :
    Invocation n := ⟨e, auth, operations m v limit⟩

structure Settled (m : Terms n) (v : View n) (limit : Nat) (auth : Ledger.Admit n) : Prop where
  financial : Accounted m v.funds (selected m v.book limit v.funds)
  installed : (execute m v limit auth).funds = (selected m v.book limit v.funds).funds
  index : Dense (execute m v limit auth).book
  unique : ((selected m v.book limit v.funds).rows.map Receipt.id).Nodup
  removed : ∀ i, Live (execute m v limit auth).book i ↔
    Live v.book i ∧ i ∉ (selected m v.book limit v.funds).rows.map Receipt.id
  cash : (execute m v limit auth).ledger.balance m.asset m.vault =
    (execute m v limit auth).funds.pool.cash * 10^28
  credits : ∀ i, i ≠ m.vault → (execute m v limit auth).ledger.balance m.asset i =
      v.ledger.balance m.asset i + ((selected m v.book limit v.funds).rows.map (credit m i)).sum
  other : ∀ a, a ≠ m.asset → (execute m v limit auth).ledger.balance a = v.ledger.balance a
  supply : (execute m v limit auth).ledger.supply = v.ledger.supply

def Checked (entries : List Entry) : Prop :=
  ∀ native, ∃ e, Bound entries e native ∧
    ∀ {n} (m : Terms n) (v : View n) (limit : Nat) (auth : Ledger.Admit n),
      m.native = native → Dense v.book → limit ≤ 4 →
      Covered m v.funds (scan v.book limit).ids →
      v.ledger.balance m.asset m.vault = v.funds.pool.cash * 10^28 →
      Separate m (selected m v.book limit v.funds).rows →
      Mapped entries [call e m v limit auth] ∧
      (operations m v limit).length ≤ (if native then 4 else 8) ∧
      ((Ledger.run auth v.ledger (operations m v limit) = none ∧
        execute m v limit auth = v ∧
        ∀ p, ¬Event v.ledger [call e m v limit auth] p) ∨
       ((∃ u, Ledger.run auth v.ledger (operations m v limit) = some u) ∧
        Settled m v limit auth))

theorem checked {entries : List Entry} (valid : approved entries)
    (roots : Roots (origins entries .transfer)) : Checked entries := by
  intro native
  have hit : name native ∈ origins entries .transfer := by
    cases native
    · exact roots.2
    · exact roots.1
  obtain ⟨e, mem, eq, path⟩ := (AssetAccess.origins_iff _).mp hit
  have role : e.role = .assetOps := by
    apply Classical.byContradiction
    intro other
    have bad := (AssetAccess.exception valid mem path other).2
    rw [eq] at bad
    cases native <;> simp [name, AssetAccess.stale, AssetAccess.sync] at bad
  refine ⟨e, ⟨mem, eq, path, role⟩, ?_⟩
  intro n m v limit auth hn dense cap h cash sep
  subst native
  refine ⟨?_, (bounded cap h).2, ?_⟩
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    refine ⟨mem, fun op hop => ?_⟩
    obtain ⟨_, _, _, _, _, _, rfl⟩ := leg (m := m)
      (rows := (selected m v.book limit v.funds).rows) hop
    exact path
  cases ran : Ledger.run auth v.ledger (operations m v limit) with
  | none =>
    refine Or.inl ⟨rfl, by simp [execute, ran], fun p event => ?_⟩
    obtain ⟨u, ok⟩ := event.committed
    change Ledger.run auth v.ledger (operations m v limit) = some u at ok
    simp [ran] at ok
  | some out =>
    obtain ⟨index, unique, _, removed⟩ := removals dense cap m v.funds
    obtain ⟨financial, balance, credits, other, supply⟩ := reconcile h cash sep ran
    refine Or.inr ⟨⟨out, rfl⟩, financial, ?_, ?_, unique, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [execute, ran, selected] at * <;> first | rfl | assumption

end SoraSwap.LiquidationPass
