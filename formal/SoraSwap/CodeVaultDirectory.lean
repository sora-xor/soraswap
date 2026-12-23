/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeVaultLifecycle

/-!
A manager with several registered vaults, one ledger and one global
request namespace. A Fin v identifies a registered vault. A successful
request fixes that vault in the row, so claiming projects onto the vault
stored there. A tick spends one shared budget across all vaults.
-/
namespace SoraSwap.CodeVaultDirectory
open Vault
open CodeVaultIndex (Book Index)
open CodeVaultLifecycle (Schedule)
open VaultExecution (Call Records)

variable {n m v : Nat}

structure Totals where
  assets : Nat
  shares : Nat
  pending : Nat
  delay : Nat

structure Directory (n m v : Nat) where
  ledger : Ledger.State n
  slot : Nat
  totals : Fin v → Totals
  rows : Fin m → Option (Fin v × Request n)
  status : Fin m → Status
  index : Index m

def initial (cfg : Fin v → Config n) (l : Ledger.State n) (slot : Nat) : Directory n m v :=
  ⟨l,slot,fun k => ⟨0,0,0,if (cfg k).asynchronous then 1 else 0⟩,
    fun _ => none,fun _ => .waiting,CodeVaultIndex.empty⟩

def binding (d : Directory n m v) (i : Fin m) := (d.rows i).map Prod.fst

/-- This global projection is for indexing and scheduling only. Financial
    accounting is per registered vault via `project`. -/
def global (d : Directory n m v) : Book n m :=
  ⟨⟨d.ledger,0,0,0,d.slot,0,fun i => (d.rows i).map Prod.snd,d.status⟩,d.index⟩

def project (d : Directory n m v) (k : Fin v) : State n m :=
  let t := d.totals k
  ⟨d.ledger,t.assets,t.shares,t.pending,d.slot,t.delay,
   fun i => if binding d i = some k then (d.rows i).map Prod.snd else none,
   fun i => if binding d i = some k then d.status i else .waiting⟩

def Valid (d : Directory n m v) := CodeVaultIndex.Valid d.index (global d).state

variable {cfg : Fin v → Config n} {auth : Ledger.Admit n}
  {d f : Directory n m v} {k j : Fin v} {i : Fin m} {r : Request n}
  {a : Fin n} {op : Call m} {e : Event n m} {out : State n m}

theorem initial_valid (cfg : Fin v → Config n) (l : Ledger.State n) (slot : Nat) :
    Valid (initial (m := m) cfg l slot) := by
  unfold Valid
  constructor <;> simp [global, initial, CodeVaultIndex.empty] <;> omega

theorem initial_project (cfg : Fin v → Config n) (l : Ledger.State n) (slot : Nat) (k : Fin v) :
    project (initial (m := m) cfg l slot) k = Vault.initial (cfg k) l slot := by
  simp [project, binding, initial, Vault.initial]

theorem located : (project d k).request i = some r ↔ d.rows i = some (k,r) := by
  cases h : d.rows i with
  | none => simp [project, binding, h]
  | some row =>
    obtain ⟨w,r'⟩ := row
    by_cases eq : w = k <;> simp [project, binding, h, eq]

/-- Globally unique, even if the same ID is looked up at another vault. -/
theorem unique (ok : Valid d) (found : (project d k).request i = some r) :
    (∃ p, d.index.byIndex p = some i ∧ ∀ q, d.index.byIndex q = some i → q = p) ∧
    ∀ j, j ≠ k → (project d j).request i = none := by
  have row := located.mp found
  have present : (global d).state.request i = some r := by simp [global, row]
  obtain ⟨p,hit,_,_,one⟩ := CodeVaultIndex.Valid.locate ok present
  refine ⟨⟨p,hit,one⟩,?_⟩
  intro j ne
  simp [project, binding, row, Ne.symm ne]

/-- The claim vault is resolved from RequestVault. It is never an
    independent caller choice. Requests must be globally fresh. -/
def routes (d : Directory n m v) (k : Fin v) : Call m → Bool
  | .request id _ => (d.rows id).isNone
  | .claim id => binding d id == some k
  | .deposit _ => true

def install (d : Directory n m v) (k : Fin v) (e : Event n m) (s : State n m) :
    Directory n m v :=
  { d with
    ledger := s.ledger
    totals := fun j => if j = k then ⟨s.assets,s.shares,s.pending,s.delay⟩ else d.totals j
    index := CodeVaultIndex.update d.index e
    rows := match e with
      | .request a id q => fun i =>
        if i = id then some (k,⟨a,q,d.slot + (d.totals k).delay⟩) else d.rows i
      | _ => d.rows
    status := match e with
      | .request _ id _ => fun i => if i = id then .waiting else d.status i
      | .claim _ id _ => fun i => if i = id then .paid else d.status i
      | _ => d.status }

def execute (cfg : Fin v → Config n) (auth : Ledger.Admit n) (d : Directory n m v)
    (k : Fin v) (a : Fin n) (op : Call m) : Option (Event n m × Directory n m v) := do
  guard (routes d k op)
  let (ev,t) ← VaultExecution.Projection.execute (cfg k) auth (project d k) a op
  return (ev,install d k ev t)

def commit (cfg : Fin v → Config n) (auth : Ledger.Admit n) (d : Directory n m v)
    (k : Fin v) (a : Fin n) (op : Call m) : Directory n m v :=
  ((execute cfg auth d k a op).map Prod.snd).getD d

theorem correspondence : execute cfg auth d k a op = some (e,f) ↔
    routes d k op = true ∧ Records a op e ∧
    ∃ t, Step (cfg k) auth (project d k) e t ∧ f = install d k e t := by
  have fail : (failure : Option Unit) = none := rfl
  by_cases route : routes d k op = true
  · simp [execute, guard, route, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨ev,t,success,rfl,rfl⟩
      obtain ⟨record,step⟩ := VaultExecution.sound success
      exact ⟨record,t,step,rfl⟩
    · rintro ⟨record,t,step,rfl⟩
      exact ⟨_,_,VaultExecution.complete record step,rfl,rfl⟩
  · simp [execute, guard, route, fail]

theorem rejected (failed : execute cfg auth d k a op = none) : commit cfg auth d k a op = d :=
  by simp [commit, failed]

theorem occupied (found : d.rows i = some (k,r)) (cfg : Fin v → Config n)
    (auth : Ledger.Admit n) (j : Fin v) (a : Fin n) (q : Nat) :
    execute cfg auth d j a (.request i q) = none ∧ commit cfg auth d j a (.request i q) = d ∧
    (j ≠ k → execute cfg auth d j a (.claim i) = none) := by
  have fail : (failure : Option Unit) = none := rfl
  simp [commit, execute, routes, binding, found, guard, fail]
  intro h
  simp [Ne.symm h]

private theorem selected (route : routes d k op = true) (record : Records a op e)
    (step : Step (cfg k) auth (project d k) e out) :
    project (install d k e out) k = out := by
  cases record with
  | deposit => cases step; simp [project, install, binding]; exact ⟨rfl,rfl⟩
  | request id q =>
    cases step
    simp [project, install, binding]
    constructor
    · funext i
      change _ = if i = id then some ⟨a,q,d.slot + (d.totals k).delay⟩ else (project d k).request i
      by_cases eq : i = id <;> simp [project,binding,eq]
      split <;> split <;> first | rfl | grind
    · funext i
      change _ = if i = id then .waiting else (project d k).status i
      by_cases eq : i = id <;> simp [project,binding,eq]
      split <;> split <;> first | rfl | grind
  | claim id q =>
    simp [routes] at route
    cases step
    simp [project, install, binding]
    refine ⟨rfl,?_⟩
    funext i
    change _ = if i = id then .paid else (project d k).status i
    unfold binding at route
    by_cases eq : i = id <;> simp [project,binding,eq,route]
    rfl

private theorem foreign (other : j ≠ k) (route : routes d k op = true)
    (record : Records a op e) :
    project (install d k e out) j = {project d j with ledger := out.ledger} := by
  cases record with
  | deposit => simp [project, install, binding, other]; exact ⟨rfl,rfl⟩
  | request id q =>
    simp [routes] at route
    simp [project, install, binding, other]
    constructor <;> funext i <;> by_cases eq : i = id <;>
      simp [eq, route, Ne.symm other]
    all_goals split <;> split <;> first | rfl | grind
  | claim id q =>
    simp [routes] at route
    unfold binding at route
    simp [project, install, binding, other]
    refine ⟨rfl,?_⟩
    funext i
    by_cases eq : i = id <;> simp [eq, route, Ne.symm other]
    rfl

theorem effects (success : execute cfg auth d k a op = some (e,f)) :
    Step (cfg k) auth (project d k) e (project f k) ∧
    f.index = CodeVaultIndex.update d.index e ∧ f.slot = d.slot ∧
    ∀ j, j ≠ k → project f j = {project d j with ledger := f.ledger} := by
  obtain ⟨route,record,t,step,rfl⟩ := correspondence.mp success
  exact ⟨by rw [selected route record step]; exact step,rfl,rfl,
    fun _ other => foreign other route record⟩

theorem preserves (ok : Valid d) (success : execute cfg auth d k a op = some (e,f)) :
    Valid f := by
  obtain ⟨route,record,t,_,rfl⟩ := correspondence.mp success
  unfold Valid at *
  cases record with
  | request id q =>
    simp [routes] at route
    refine ok.push (id := id) (r := ⟨a,q,d.slot + (d.totals k).delay⟩)
      (by simp [global,route]) ?_
    intro i
    by_cases eq : i = id <;> simp [global, install, eq]
  | _ => exact ok.same rfl

theorem valid_commit (ok : Valid d) (cfg : Fin v → Config n) (auth : Ledger.Admit n)
    (k : Fin v) (a : Fin n) (op : Call m) : Valid (commit cfg auth d k a op) := by
  unfold commit
  cases h : execute cfg auth d k a op with
  | none => exact ok
  | some pair =>
    obtain ⟨ev,t⟩ := pair
    exact preserves ok h

/-- Scan once, without restarting the counter or cursor at vault boundaries. -/
def tick (d : Directory n m v) (h : Schedule) : Directory n m v × Schedule :=
  let t := CodeVaultLifecycle.tick (global d) h
  ({d with status := t.1.state.status},t.2)

theorem global_tick (d : Directory n m v) (h : Schedule) :
    (global (tick d h).1,(tick d h).2) = CodeVaultLifecycle.tick (global d) h :=
  Prod.ext (CodeVaultLifecycle.frame (global d) h).symm rfl

theorem valid_tick (ok : Valid d) (h : Schedule) : Valid (tick d h).1 :=
  CodeVaultIndex.Valid.same ok rfl

theorem readonly (d : Directory n m v) (h : Schedule) :
    (tick d h).1.ledger = d.ledger ∧ (tick d h).1.totals = d.totals ∧
    (tick d h).1.index = d.index ∧ (tick d h).1.rows = d.rows ∧ (tick d h).1.slot = d.slot :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Filtering before or after a tick agrees, provided the filtered scan
    still consumes every position of the global directory. -/
theorem project_tick (d : Directory n m v) (k : Fin v) (h : Schedule) :
    (project (tick d h).1 k,(tick d h).2) =
      ((CodeVaultLifecycle.tick ⟨project d k,d.index⟩ h).1.state,
       (CodeVaultLifecycle.tick ⟨project d k,d.index⟩ h).2) := by
  let b : Book n m := ⟨project d k,d.index⟩
  have same : (project (tick d h).1 k).status =
      (CodeVaultLifecycle.tick b h).1.state.status := by
    funext i
    change (if binding d i = some k then
      (CodeVaultLifecycle.tick (global d) h).1.state.status i else .waiting) = _
    rw [CodeVaultLifecycle.status, CodeVaultLifecycle.status]
    by_cases hit : binding d i = some k
    · simp [b,project,global,CodeVaultLifecycle.promote,hit]
      rfl
    · simp [b,project,CodeVaultLifecycle.promote,hit]
  apply Prod.ext
  · change project _ _ = (CodeVaultLifecycle.tick b h).1.state
    rw [CodeVaultLifecycle.frame b h]
    change project (tick d h).1 k =
      {project d k with status := (CodeVaultLifecycle.tick b h).1.state.status}
    rw [← same]
    rfl
  · by_cases due : CodeVaultLifecycle.Due d.slot h
    · simp [tick,CodeVaultLifecycle.tick,global,project,CodeVaultLifecycle.Due,due.1,due.2]
    · simp [tick,CodeVaultLifecycle.tick,global,project,due]

theorem tick_run (d : Directory n m v) (k : Fin v) (h : Schedule)
    (c : Config n) (auth : Ledger.Admit n) :
    Run c auth (project d k) (project (tick d h).1 k) := by
  rw [(Prod.mk.inj (project_tick d k h)).1]
  exact CodeVaultLifecycle.tick_run c auth ⟨project d k,d.index⟩ h

theorem tick_accounted (ok : ∀ k, VaultRelease.Valid (cfg k) (project d k)) (h : Schedule) :
    ∀ k, VaultRelease.Valid (cfg k) (project (tick d h).1 k) := by
  intro k
  have prior := CodeVaultIndex.Later.refl (c := cfg k) (Book.mk (project d k) d.index)
  have keep := (CodeVaultLifecycle.later prior h).accounted
  rw [(Prod.mk.inj (project_tick d k h)).1]
  exact (ok k).later keep

/-- Sufficient conditions for the selected call to preserve another
    vault's funding. Shared underlying assets are allowed. The host must
    prevent debits of another vault's reserves, beyond registration checks. -/
def Respects (src other : Config n) (a : Fin n) : Call m → Prop
  | .deposit _ => other.share ≠ src.share ∧
      (other.underlying = src.underlying → other.custody ≠ a)
  | .request _ _ => other.share ≠ src.share ∧
      (other.underlying = src.share → other.custody ≠ a)
  | .claim _ => other.underlying = src.underlying → other.custody ≠ src.custody

private theorem neutral {c : Config n} {s : State n m} {l : Ledger.State n} {tx : Ledger.Op n}
    (old : VaultRelease.Valid c s) (moved : Ledger.step auth s.ledger tx = some l)
    (supply : c.share = tx.asset → Ledger.issued tx.action = 0 ∧ Ledger.destroyed tx.action = 0)
    (funds : c.underlying = tx.asset → Ledger.debit c.custody tx.action = 0) :
    VaultRelease.Valid c {s with ledger := l} := by
  have same : l.supply c.share = s.ledger.supply c.share := by
    by_cases eq : c.share = tx.asset
    · have amount := (Ledger.exact_step moved).2.2
      rw [(supply eq).1,(supply eq).2] at amount
      rw [eq]
      exact amount
    · exact (Ledger.frame moved _ eq).2.1
  have reserve : s.ledger.balance c.underlying c.custody ≤ l.balance c.underlying c.custody := by
    by_cases eq : c.underlying = tx.asset
    · have amount := ((Ledger.exact_step moved).2.1 c.custody).2
      rw [funds eq] at amount
      rw [eq]
      omega
    · rw [(Ledger.frame moved _ eq).2.2]; exact Nat.le_refl _
  refine ⟨⟨Ledger.preserves moved old.sound.ledger, old.sound.oneToOne,
    same.trans old.sound.supply, Nat.le_trans old.sound.custody reserve, old.sound.pending,
    old.sound.delay, old.sound.terms⟩, ?_⟩
  intro debt
  have registered := old.registered debt
  change l.policy c.underlying ≠ .absent
  by_cases eq : c.underlying = tx.asset
  · simp [Ledger.step] at moved
    obtain ⟨_,rfl⟩ := moved
    change (if c.underlying = tx.asset then
      Ledger.nextPolicy (s.ledger.policy c.underlying) tx.action
      else s.ledger.policy c.underlying) ≠ .absent
    simp [eq, Ledger.nextPolicy] at registered ⊢
    cases tx.action <;> simp [registered]
    split <;> simp [registered]
  · rw [(Ledger.frame moved _ eq).1]
    exact registered

private theorem protected_funds {c z : Config n} {s t u : State n m}
    (old : VaultRelease.Valid z u) (same : u.ledger = s.ledger)
    (safe : Respects c z a op) (record : Records a op e) (step : Step c auth s e t) :
    VaultRelease.Valid z {u with ledger := t.ledger} := by
  cases record with
  | deposit =>
    cases step with
    | deposit _ _ _ _ _ _ paid minted =>
      rw [← same] at paid
      have moved := neutral old paid (fun _ => ⟨rfl,rfl⟩)
        (fun h => by simp [Ledger.debit, safe.2 h])
      have result := neutral moved minted (fun h => (safe.1 h).elim) (fun _ => rfl)
      exact result
  | request =>
    cases step with
    | request _ _ _ _ _ _ _ _ burned =>
      rw [← same] at burned
      exact neutral old burned (fun h => (safe.1 h).elim)
        (fun h => by simp [Ledger.debit, safe.2 h])
  | claim =>
    cases step with
    | claim _ _ _ _ _ _ _ paid =>
      rw [← same] at paid
      exact neutral old paid (fun _ => ⟨rfl,rfl⟩)
        (fun h => by simp [Ledger.debit, safe h])

theorem accounted (ok : ∀ j, VaultRelease.Valid (cfg j) (project d j))
    (safe : ∀ j, j ≠ k → Respects (cfg k) (cfg j) a op) (auth : Ledger.Admit n) :
    ∀ j, VaultRelease.Valid (cfg j) (project (commit cfg auth d k a op) j) := by
  intro j
  unfold commit
  cases h : execute cfg auth d k a op with
  | none => exact ok j
  | some pair =>
    obtain ⟨ev,t⟩ := pair
    change VaultRelease.Valid (cfg j) (project t j)
    obtain ⟨step,_,_,frame⟩ := effects h
    by_cases eq : j = k
    · subst j
      exact (ok k).step step
    · rw [frame j eq]
      exact protected_funds (s := project d k) (t := project t k) (ok j) rfl (safe j eq) (correspondence.mp h).2.1 step

theorem advanced {slot : Nat} (ok : Valid d)
    (sound : ∀ k, VaultRelease.Valid (cfg k) (project d k)) (height : d.slot ≤ slot) :
    Valid {d with slot} ∧ ∀ k, VaultRelease.Valid (cfg k) (project {d with slot} k) :=
  ⟨CodeVaultIndex.Valid.same ok rfl,
    fun k => (sound k).step (.advance (auth := fun _ _ => false) (project d k) slot height)⟩

/-- Interleaving calls, changing grants, advancing heights and ticking
    cannot remove a row or reopen one that is already paid. -/
inductive Later (cfg : Fin v → Config n) : Directory n m v → Directory n m v → Prop where
  | refl (d : Directory n m v) : Later cfg d d
  | call {d f : Directory n m v} (prior : Later cfg d f) (auth : Ledger.Admit n) (k : Fin v)
      (a : Fin n) (op : Call m) : Later cfg d (commit cfg auth f k a op)
  | advance {d f : Directory n m v} (prior : Later cfg d f) (slot : Nat) (height : f.slot ≤ slot) :
    Later cfg d {f with slot}
  | scan {d f : Directory n m v} (prior : Later cfg d f) (h : Schedule) : Later cfg d (tick f h).1

theorem Later.saved (later : Later cfg d f) (ok : Valid d) (row : d.rows i = some (k,r))
    {p : Nat} (atIndex : d.index.byIndex p = some i) :
    Valid f ∧ f.index.byIndex p = some i ∧ f.rows i = some (k,r) ∧
    (d.status i = .paid → f.status i = .paid) := by
  induction later with
  | refl => exact ⟨ok,atIndex,row,id⟩
  | advance _ _ _ ih => exact ⟨CodeVaultIndex.Valid.same ih.1 rfl,ih.2⟩
  | @scan u _ h ih =>
    refine ⟨valid_tick ih.1 h,ih.2.1,ih.2.2.1,?_⟩
    intro paid
    have current : (global u).state.status i = .paid := ih.2.2.2 paid
    change (CodeVaultLifecycle.tick (global u) h).1.state.status i = .paid
    rw [CodeVaultLifecycle.status]
    cases hq : ((global u).state.request i).map Request.due <;>
      simp [CodeVaultLifecycle.promote, current, hq]
  | @call u _ grant j a op ih =>
    obtain ⟨valid,pos,found,closed⟩ := ih
    unfold commit
    cases h : execute cfg grant u j a op with
    | none => exact ⟨valid,pos,found,closed⟩
    | some pair =>
      obtain ⟨ev,t⟩ := pair
      refine ⟨preserves valid h,?_,?_⟩
      · change t.index.byIndex p = some i
        rw [(effects h).2.1]
        exact CodeVaultIndex.retained valid pos ev
      obtain ⟨route,record,out,_,rfl⟩ := correspondence.mp h
      cases record with
      | deposit => exact ⟨found,closed⟩
      | request name q =>
        have ne : i ≠ name := by
          intro same
          subst name
          simp [routes,found] at route
        simpa [install,ne] using And.intro found closed
      | claim name q =>
        refine ⟨found,?_⟩
        by_cases eq : i = name <;> simp [install,eq] <;> exact closed

theorem no_replay (later : Later cfg d f) (ok : Valid d) (row : d.rows i = some (k,r))
    (paid : d.status i = .paid) (grant : Ledger.Admit n) (j : Fin v) (actor : Fin n) :
    execute cfg grant f j actor (.claim i) = none ∧ commit cfg grant f j actor (.claim i) = f := by
  obtain ⟨p,pos,_⟩ := (unique ok (located.mpr row)).1
  obtain ⟨_,_,current,closed⟩ := later.saved ok row pos
  have failed : execute cfg grant f j actor (.claim i) = none := by
    by_cases eq : j = k
    · subst j
      have fail : (failure : Option Unit) = none := rfl
      simp [execute, routes, binding, current, VaultExecution.Projection.execute,
        project, closed paid, guard, fail]
    · exact (occupied current cfg grant j actor 1).2.2 eq
  exact ⟨failed,rejected failed⟩

theorem settled (paid : execute cfg auth d k a (.claim i) = some (e,f)) :
    ∃ r, d.rows i = some (k,r) ∧ f.rows i = some (k,r) ∧
      r.owner = a ∧ e = .claim a i r.amount ∧ f.status i = .paid := by
  obtain ⟨_,record,t,step,rfl⟩ := correspondence.mp paid
  cases record
  cases step with
  | claim _ _ r _ found owner _ _ =>
    exact ⟨r,located.mp found,located.mp found,owner,rfl,by simp [install]⟩

/-- Once paid, the same ID can neither be redeemed nor issued again,
    regardless of which vault, caller or grant is tried next. -/
theorem finality {u : Directory n m v} (ok : Valid d)
    (paid : execute cfg auth d k a (.claim i) = some (e,f)) (later : Later cfg f u)
    (grant : Ledger.Admit n) (j : Fin v) (actor : Fin n) (q : Nat) :
    execute cfg grant u j actor (.claim i) = none ∧
    execute cfg grant u j actor (.request i q) = none := by
  obtain ⟨r,_,row,_,_,closed⟩ := settled paid
  have valid := preserves ok paid
  obtain ⟨p,pos,_⟩ := (unique valid (located.mpr row)).1
  have last := (later.saved valid row pos).2.2.1
  exact ⟨(no_replay later valid row closed grant j actor).1,
    (occupied last cfg grant j actor q).1⟩

end SoraSwap.CodeVaultDirectory
