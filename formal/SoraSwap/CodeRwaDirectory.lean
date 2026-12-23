/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Redemption

/-!
All issued markets of one rwa.market contract share the execution account,
a ledger and the redemption ID namespace. Each row contains its market.
The saved share asset is represented by that market's immutable share ID.
As in Redemption, assume authenticated roles, successful storage and asset
lookups, stable NAV ticks and representable nonnegative economic inputs.
-/
namespace SoraSwap.CodeRwaDirectory
open Redemption (Config Ticket State Action)
open Ledger (Asset Admit)

variable {n m v : Nat}

structure Market (n : Nat) where
  controller : Fin n
  share : Asset
  nav : Asset
  tick : Nat
  price : Nat
  total : Nat
  reserved : Nat
  status : Nat
  window : Nat

structure Directory (n m v : Nat) where
  ledger : Ledger.State n
  custody : Fin n
  markets : Fin v → Option (Market n)
  rows : Fin m → Option (Fin v × Ticket n)

def empty (l : Ledger.State n) (custody : Fin n) : Directory n m v :=
  ⟨l,custody,fun _ => none,fun _ => none⟩

def config (d : Directory n m v) (w : Market n) : Config n :=
  ⟨w.controller,d.custody,w.share,w.nav,w.tick⟩

def binding (d : Directory n m v) (id : Fin m) := (d.rows id).map Prod.fst

/-- The call interpreter sees global ticket presence even for a request
    attempted on another market. -/
def view (d : Directory n m v) (w : Market n) : State n m :=
  ⟨d.ledger,w.price,w.total,w.reserved,w.status,w.window,fun i => (d.rows i).map Prod.snd⟩

def project (d : Directory n m v) (k : Fin v) (w : Market n) : State n m :=
  {view d w with
    ticket := fun i =>
      if binding d i = some k then (d.rows i).map Prod.snd else none}

def target (d : Directory n m v) (k : Fin v) : Action m → Fin v
  | .settle id | .cancel id => (binding d id).getD k
  | _ => k

/-- The tick comes from the NAV asset definition. Issuance itself has
    no precision guard. The reported total is not a ledger mint. -/
def issue (d : Directory n m v) (k : Fin v) (actor : Fin n)
    (share nav : Asset) (tick price total : Nat) : Option (Directory n m v) :=
  if (d.markets k).isNone ∧ 0 < price ∧ 0 < total then
    some {d with markets := fun j =>
      if j = k then some ⟨actor,share,nav,tick,price,total,0,1,7200⟩ else d.markets j}
  else none

def Market.post (w : Market n) (s : State n m) : Market n :=
  {w with
    price := s.price, total := s.total, reserved := s.reserved,
    status := s.status, window := s.window}

def touch : Action m → Option (Fin m)
  | .request i _ _ | .settle i | .cancel i => some i
  | _ => none

def install (d : Directory n m v) (k : Fin v) (w : Market n) (op : Action m) (s : State n m) :
    Directory n m v :=
  {d with
    ledger := s.ledger
    markets := fun j => if j = k then some (w.post s) else d.markets j
    rows := fun i => if touch op = some i then (s.ticket i).map (k,·) else d.rows i}

def execute (auth : Admit n) (d : Directory n m v) (k : Fin v)
    (actor : Fin n) (slot : Nat) (op : Action m) : Option (Directory n m v) := do
  let j := target d k op
  let w ← d.markets j
  let s ← Redemption.Projection.execute (config d w) auth (view d w) actor slot op
  return install d j w op s

def commit (auth : Admit n) (d : Directory n m v) (k : Fin v)
    (actor : Fin n) (slot : Nat) (op : Action m) : Directory n m v :=
  (execute auth d k actor slot op).getD d

variable {d f : Directory n m v} {k j : Fin v} {w : Market n} {i : Fin m} {r : Ticket n}
  {auth : Admit n} {actor : Fin n} {slot : Nat} {op : Action m} {s : State n m}

theorem issued {share nav : Asset} {tick price total : Nat}
    (ok : issue d k actor share nav tick price total = some f) :
    d.markets k = none ∧ 0 < price ∧ 0 < total ∧
    f.markets k = some ⟨actor,share,nav,tick,price,total,0,1,7200⟩ ∧
    f.ledger = d.ledger ∧ f.custody = d.custody ∧ f.rows = d.rows ∧
    ∀ j, j ≠ k → f.markets j = d.markets j := by
  unfold issue at ok
  split at ok
  · rename_i guard
    cases ok
    exact ⟨Option.isNone_iff_eq_none.mp guard.1,guard.2.1,guard.2.2,by simp,
      rfl,rfl,rfl,fun j ne => by simp [ne]⟩
  · contradiction

theorem located : (project d k w).ticket i = some r ↔ d.rows i = some (k,r) := by
  cases h : d.rows i with
  | none => simp [project, binding, h]
  | some row =>
    obtain ⟨u,t⟩ := row
    by_cases eq : u = k <;> simp [project,binding,h,eq]

theorem routed (row : d.rows i = some (j,r)) (k : Fin v) :
    target d k (.settle i) = j ∧ target d k (.cancel i) = j := by
  simp [target,binding,row]

theorem correspondence : execute auth d k actor slot op = some f ↔
    ∃ w s, d.markets (target d k op) = some w ∧
      Redemption.Projection.execute (config d w) auth (view d w) actor slot op = some s ∧
      install d (target d k op) w op s = f := by
  simp [execute, Option.bind_eq_some_iff]

theorem rejected (failed : execute auth d k actor slot op = none) :
    commit auth d k actor slot op = d := by simp [commit,failed]

theorem occupied (row : d.rows i = some (j,r)) (auth : Admit n) (k : Fin v)
    (a : Fin n) (slot q low : Nat) : execute auth d k a slot (.request i q low) = none := by
  cases h : d.markets k <;>
    simp [execute,target,h,Redemption.Projection.execute,view,row]

private theorem scope
    (ok : Redemption.Projection.execute (config d w) auth (view d w) actor slot op = some s)
    (atID : touch op = some i) (row : d.rows i = some (j,r)) :
    target d k op = j := by
  cases op <;> simp [touch] at atID
  · subst i
    have free := (Redemption.lock ok).2.1
    simp [view,row] at free
  · subst i; exact (routed row _).1
  · subst i; exact (routed row _).2

private theorem other_ticket
    (ok : Redemption.Projection.execute (config d w) auth (view d w) actor slot op = some s)
    (other : j ≠ target d k op) :
    (project (install d (target d k op) w op s) j w).ticket = (project d j w).ticket := by
  funext id
  by_cases same : touch op = some id
  · have away : binding d id ≠ some j := by
      intro h
      obtain ⟨r,row⟩ : ∃ r, d.rows id = some (j,r) := by simpa [binding] using h
      exact other (scope ok same row).symm
    have after : binding (install d (target d k op) w op s) id ≠ some j := by
      cases h : s.ticket id <;> simp [binding,install,same,h, Ne.symm other]
    simp [project,away,after]
  · simp [project,binding,install,same]
    split <;> split <;> first | rfl | grind

private def narrow (d : Directory n m v) (k : Fin v) (w : Market n)
    (op : Action m) (s : State n m) : State n m :=
  {s with ticket := fun i => if touch op = some i then s.ticket i else (project d k w).ticket i}

private theorem projection (d : Directory n m v) (k : Fin v) (w : Market n)
    (op : Action m) (s : State n m) :
    project (install d k w op s) k (w.post s) = narrow d k w op s := by
  suffices agree : (project (install d k w op s) k (w.post s)).ticket =
      (narrow d k w op s).ticket by
    change {s with ticket := (project (install d k w op s) k (w.post s)).ticket} = _
    rw [agree]
    rfl
  funext id
  unfold narrow project
  by_cases same : touch op = some id
  · cases h : s.ticket id <;> simp [binding,install,same,h]
  · simp [binding,install,same]
    split <;> split <;> first | rfl | grind

private theorem reads (d : Directory n m v) (k : Fin v) (w : Market n) (i : Fin m) :
    (project d ((binding d i).getD k) w).ticket i = (view d w).ticket i := by
  cases h : d.rows i <;> simp [view,project,binding,h]

open Redemption.Projection (put)

private theorem focus (x y : State n m) (i : Fin m) (r : Ticket n) :
    (fun z => if some i = some z then put x i r z else y.ticket z) = put y i r := by
  funext z
  by_cases eq : z = i
  · simp [eq,put]
  · simp [eq,put,Ne.symm eq]

/-- Every successful global action restricts to the original single-market
    projection. Global name collisions may deny additional requests. -/
theorem selected
    (ok : Redemption.Projection.execute (config d w) auth (view d w) actor slot op = some s)
    (k : Fin v) :
    let j := target d k op
    Redemption.Projection.execute (config d w) auth (project d j w) actor slot op =
      some (project (install d j w op s) j (w.post s)) := by
  dsimp only
  rw [projection]
  cases op with
  | report | window =>
    simp only [Redemption.Projection.execute] at ok
    split at ok
    · rename_i guard
      cases ok
      rw [Redemption.Projection.execute]
      split
      · rfl
      · rename_i denied
        exact (denied guard).elim
    · contradiction
  | request id q low =>
    have empty : (project d k w).ticket id = none := by
      have free := (Redemption.lock ok).2.1
      simp [view] at free
      simp [project,free]
    simp only [Redemption.Projection.execute] at ok
    split at ok
    · rename_i guard
      obtain ⟨out,moved,rfl⟩ := Option.map_eq_some_iff.mp ok
      rw [target] <;> try (intros; contradiction)
      simp only [Redemption.Projection.execute]
      split
      · rw [show (project d k w).ledger = (view d w).ledger from rfl, moved]
        simp only [Option.map_some,narrow,touch]
        erw [focus]
        rfl
      · rename_i denied
        exact (denied ⟨guard.1,by simp [empty],guard.2.2⟩).elim
    · contradiction
  | settle id | cancel id =>
    obtain ⟨r,found,run⟩ := Option.bind_eq_some_iff.mp ok
    split at run
    · rename_i guard
      obtain ⟨out,moved,rfl⟩ := Option.map_eq_some_iff.mp run
      rw [target]
      simp only [Redemption.Projection.execute,reads,found,Option.bind_some]
      split
      · rw [show (project d ((binding d id).getD k) w).ledger =
          (view d w).ledger from rfl,moved]
        simp only [Option.map_some,narrow,touch]
        erw [focus]
        rfl
      · rename_i denied
        exact (denied guard).elim
    · contradiction

theorem effects (ok : execute auth d k actor slot op = some f) :
    let j := target d k op
    ∃ w t, d.markets j = some w ∧ f.markets j = some t ∧
      config f t = config d w ∧ f.custody = d.custody ∧
      Redemption.Projection.execute (config d w) auth (project d j w) actor slot op =
        some (project f j t) ∧
      ∀ l, l ≠ j → f.markets l = d.markets l ∧
        ∀ u, project f l u = {project d l u with ledger := f.ledger} := by
  obtain ⟨w,s,atMarket,run,rfl⟩ := correspondence.mp ok
  refine ⟨w,w.post s,atMarket,by simp [install],rfl,rfl,selected run k,?_⟩
  intro l diff
  refine ⟨by simp [install,diff],?_⟩
  intro u
  have h := other_ticket run diff
  change {project d l u with
    ledger := s.ledger,
    ticket := (project (install d (target d k op) w op s) l w).ticket} = _
  rw [h]
  rfl

/-- Markets may use the same shares. Collateral is checked against their
    sum at the common execution account, never just each market in isolation. -/
def units (coin : Asset) : Option (Market n) → Nat
  | none => 0
  | some w => if w.share = coin then w.reserved else 0

def reserved (d : Directory n m v) (coin : Asset) : Nat :=
  ((List.finRange v).map fun j => units coin (d.markets j)).sum

structure Valid (d : Directory n m v) : Prop where
  backed : Ledger.Backed d.ledger
  linked : ∀ i k r, d.rows i = some (k,r) → ∃ w, d.markets k = some w
  reports : ∀ j w, d.markets j = some w →
    Redemption.pending (project d j w).ticket = w.reserved ∧ w.reserved ≤ w.total
  held : ∀ coin, reserved d coin ≤ d.ledger.balance coin d.custody

private theorem zeros {a : Type} (l : List a) : (l.map fun _ => (0 : Nat)).sum = 0 := by
  induction l <;> simp_all

theorem initial {l : Ledger.State n} (backed : Ledger.Backed l) (custody : Fin n) :
    Valid (empty (m := m) (v := v) l custody) := by
  refine ⟨backed,by simp [empty],by simp [empty],?_⟩
  intro coin
  change ((List.finRange v).map fun _ => (0 : Nat)).sum ≤ _
  rw [zeros]
  exact Nat.zero_le _

theorem included (hit : d.markets k = some w) : w.reserved ≤ reserved d w.share := by
  have part (xs : List (Fin v)) (mem : k ∈ xs) :
      units w.share (d.markets k) ≤ (xs.map fun j => units w.share (d.markets j)).sum := by
    induction xs with
    | nil => contradiction
    | cons i xs ih =>
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp mem with eq | tail
      · subst i; exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih tail) (Nat.le_add_left _ _)
  have result := part _ (List.mem_finRange k)
  rw [hit] at result
  exact (by simpa [units,reserved] using result)

theorem Valid.covered (valid : Valid d) (hit : d.markets k = some w) :
    Redemption.Covered (config d w) (project d k w) :=
  ⟨valid.backed,(valid.reports _ _ hit).1,(valid.reports _ _ hit).2,
    Nat.le_trans (included hit) (valid.held _)⟩

private theorem change_at (k : Fin v) (frame : ∀ j, j ≠ k → f.markets j = d.markets j)
    (coin : Asset) :
    reserved f coin + units coin (d.markets k) = reserved d coin + units coin (f.markets k) :=
  Ledger.sum_change (fun j => units coin (f.markets j)) (fun j => units coin (d.markets j)) k
    (fun j ne => by rw [frame j ne]) _ (List.nodup_finRange v) (List.mem_finRange k)

theorem issue_valid {share nav : Asset} {tick price total : Nat} (valid : Valid d)
    (ok : issue d k actor share nav tick price total = some f) : Valid f := by
  obtain ⟨free,_,_,row,ledger,custody,rows,frame⟩ := issued ok
  have noRows (i : Fin m) : binding f i ≠ some k := by
    intro h
    obtain ⟨r,hit⟩ : ∃ r, d.rows i = some (k,r) := by simpa [binding,rows] using h
    obtain ⟨w,before⟩ := valid.linked _ _ _ hit
    simp [free] at before
  refine ⟨by rw [ledger]; exact valid.backed,?_,?_,?_⟩
  · intro i j r hit
    by_cases same : j = k
    · subst j; exact ⟨_,row⟩
    rw [frame _ same]
    rw [rows] at hit
    exact valid.linked _ _ _ hit
  · intro j w hit
    by_cases same : j = k
    · subst j
      cases row.symm.trans hit
      have none : (project f k ⟨actor,share,nav,tick,price,total,0,1,7200⟩).ticket =
          fun _ => none := by
        funext i
        simp [project,noRows i]
      rw [none]
      exact ⟨zeros _,Nat.zero_le _⟩
    rw [frame _ same] at hit
    have ticket : (project f j w).ticket = (project d j w).ticket := by
      unfold project binding
      rw [rows]
    rw [ticket]
    exact valid.reports _ _ hit
  · intro coin
    have eq := change_at k frame coin
    simp [free,row,units] at eq
    rw [eq,ledger,custody]
    exact valid.held _

/-- Sufficient host separation. A transfer from the execution account
    back to itself cannot fund a new ticket. A controller cannot use
    escrowed shares of any market as the source of a NAV payment. -/
def Protected (d : Directory n m v) (k : Fin v) (actor : Fin n) (op : Action m) :=
  ∀ w, d.markets (target d k op) = some w →
    Redemption.Separate (config d w) actor op ∧
    (∀ i, op = .settle i → 0 < reserved d w.nav → actor ≠ d.custody)

private theorem custody {t : Market n}
    (valid : Valid d) (hit : d.markets j = some w) (next : f.markets j = some t)
    (fixed : config f t = config d w) (frame : ∀ l, l ≠ j → f.markets l = d.markets l)
    (step : Redemption.Projection.execute (config d w) auth (project d j w) actor slot op =
      some (project f j t))
    (sep : Redemption.Separate (config d w) actor op)
    (nav : ∀ i, op = .settle i → 0 < reserved d w.nav → actor ≠ d.custody)
    (coin : Asset) : reserved f coin ≤ f.ledger.balance coin f.custody := by
  have old := valid.held coin
  have delta := change_at j frame coin
  have same : t.share = w.share := congrArg Config.share fixed
  have address : f.custody = d.custody := congrArg Config.custody fixed
  rw [address]
  simp only [hit,next,units,same] at delta
  cases op with
  | report | window =>
    simp only [Redemption.Projection.execute] at step
    split at step
    · have eq := Option.some.inj step
      have lock : w.reserved = t.reserved := congrArg State.reserved eq
      have ledger : d.ledger = f.ledger := congrArg State.ledger eq
      rw [lock] at delta
      rw [← ledger]
      omega
    · contradiction
  | request id q low =>
    obtain ⟨_,_,_,_,_,_,lock,moved⟩ := Redemption.lock step
    change t.reserved = w.reserved + q at lock
    change Ledger.step auth d.ledger ⟨w.share,.transfer actor d.custody q⟩ =
      some f.ledger at moved
    by_cases hitCoin : w.share = coin
    · subst coin
      have bal := ((Ledger.exact_step moved).2.1 d.custody).2
      have apart : d.custody ≠ actor := Ne.symm sep
      simp [Ledger.debit,Ledger.credit,apart] at bal
      simp only [↓reduceIte] at delta
      omega
    · simp only [hitCoin,↓reduceIte] at delta
      rw [(Ledger.frame moved coin (Ne.symm hitCoin)).2.2]
      omega
  | cancel id =>
    obtain ⟨r,_,_,_,_,_,lock,moved⟩ := Redemption.cancellation step
    change t.reserved + r.shares = w.reserved at lock
    change Ledger.step auth d.ledger ⟨w.share,.transfer d.custody r.owner r.shares⟩ =
      some f.ledger at moved
    by_cases hitCoin : w.share = coin
    · subst coin
      have bal := ((Ledger.exact_step moved).2.1 d.custody).2
      simp [Ledger.debit,Ledger.credit] at bal
      simp only [↓reduceIte] at delta
      omega
    · simp only [hitCoin,↓reduceIte] at delta
      rw [(Ledger.frame moved coin (Ne.symm hitCoin)).2.2]
      omega
  | settle id =>
    obtain ⟨caller,r,_,_,_,_,_,lock,batch⟩ := Redemption.settlement step
    change t.reserved + r.shares = w.reserved at lock
    rw [← caller] at batch
    change Ledger.run auth d.ledger [⟨w.nav,.transfer actor r.owner r.payout⟩,
      ⟨w.share,.transfer d.custody actor r.shares⟩] = some f.ledger at batch
    have bal := (Accounting.exact_batch coin d.custody batch).1
    by_cases active : 0 < reserved d coin
    · have apart : w.nav = coin → d.custody ≠ actor := by
        intro eq
        exact Ne.symm (nav id rfl (eq.symm ▸ active))
      by_cases payout : w.nav = coin
      · simp [Accounting.sumFor,Ledger.debit,Ledger.credit,payout,apart payout] at bal
        by_cases shares : w.share = coin <;> simp [shares] at delta bal <;> omega
      · simp [Accounting.sumFor,Ledger.debit,Ledger.credit,payout] at bal
        by_cases shares : w.share = coin <;> simp [shares] at delta bal <;> omega
    · by_cases shares : w.share = coin <;> simp [shares] at delta <;> omega

theorem preserves (valid : Valid d) (ok : execute auth d k actor slot op = some f)
    (safe : Protected d k actor op) : Valid f := by
  obtain ⟨w,t,hit,next,fixed,_,step,frame⟩ := effects ok
  obtain ⟨sep,nav⟩ := safe w hit
  have localValid := Redemption.preserves (valid.covered hit) step sep
  refine ⟨localValid.backed,?_,?_,custody valid hit next fixed
    (fun l ne => (frame l ne).1) step sep nav⟩
  · intro i j r row
    by_cases eq : j = target d k op
    · subst j; exact ⟨_,next⟩
    obtain ⟨markets,same⟩ := frame j eq
    have h := (located (w := w)).mpr row
    rw [same] at h
    have old : (project d j w).ticket i = some r := h
    rw [markets]
    exact valid.linked _ _ _ (located.mp old)
  · intro j u atMarket
    by_cases eq : j = target d k op
    · subst j
      cases next.symm.trans atMarket
      exact ⟨localValid.reserved,localValid.reported⟩
    obtain ⟨markets,same⟩ := frame j eq
    rw [markets] at atMarket
    rw [same]
    exact valid.reports _ _ atMarket

theorem accounted (valid : Valid d) (safe : Protected d k actor op)
    (auth : Admit n) (slot : Nat) : Valid (commit auth d k actor slot op) := by
  unfold commit
  cases h : execute auth d k actor slot op with
  | none => exact valid
  | some f => exact preserves valid h safe

/-- The first transfer cannot commit alone. The ticket and all market
    records are unchanged when the share release is denied. -/
theorem rollback {mid : Ledger.State n} (row : d.rows i = some (j,r))
    (registered : d.markets j = some w)
    (paid : Ledger.step auth d.ledger ⟨w.nav,.transfer actor r.owner r.payout⟩ = some mid)
    (denied : Ledger.step auth mid ⟨w.share,.transfer d.custody actor r.shares⟩ = none)
    (k : Fin v) (slot : Nat) :
    execute auth d k actor slot (.settle i) = none ∧ commit auth d k actor slot (.settle i) = d := by
  have lookup : (view d w).ticket i = some r := by simp [view,row]
  have fail := (Redemption.rollback (c := config d w) (slot := slot) lookup paid denied).1
  simp [commit,execute,(routed row k).1,registered,fail]

end SoraSwap.CodeRwaDirectory
