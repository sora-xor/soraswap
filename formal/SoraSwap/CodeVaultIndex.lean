/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.VaultRelease

/-!
The permanent, one-based request directory in vaults/manager.ko. As in
VaultExecution, the represented records belong to one registered vault.
Here every occupied index is represented. Interleaving indices from other
vaults requires a joint directory. Counters and arithmetic must fit the host.
-/
namespace SoraSwap.CodeVaultIndex
open Vault
open VaultExecution (Call Records)

variable {n m : Nat}

structure Index (m : Nat) where
  next : Nat
  byIndex : Nat → Option (Fin m)

structure Book (n m : Nat) where
  state : State n m
  index : Index m

def empty : Index m := ⟨1, fun _ => none⟩

def append (x : Index m) (id : Fin m) : Index m :=
  ⟨x.next + 1, fun i => if i = x.next then some id else x.byIndex i⟩

def update (x : Index m) : Event n m → Index m
  | .request _ id _ => append x id
  | _ => x

/-- Every recorded request, including a paid one, keeps exactly one position. -/
structure Valid (x : Index m) (s : State n m) : Prop where
  positive : 0 < x.next
  dense : ∀ i, x.byIndex i ≠ none ↔ 0 < i ∧ i < x.next
  unique : ∀ i j id, x.byIndex i = some id → x.byIndex j = some id → i = j
  names : ∀ id, s.request id ≠ none ↔ ∃ i, x.byIndex i = some id

variable {c : Config n} {auth : Ledger.Admit n} {s t : State n m}
  {x : Index m} {id : Fin m} {i : Nat} {r : Request n} {e : Event n m}

theorem initial_valid (c : Config n) (l : Ledger.State n) (slot : Nat) :
    Valid (empty (m := m)) (Vault.initial c l slot) := by
  constructor <;> simp [empty, Vault.initial] <;> omega

theorem Valid.bounds (ok : Valid x s) (atIndex : x.byIndex i = some id) :
    0 < i ∧ i < x.next :=
  (ok.dense i).mp (by simp [atIndex])

theorem Valid.unused (ok : Valid x s) : x.byIndex x.next = none := by
  by_cases used : x.byIndex x.next = none
  · exact used
  · exact ((Nat.lt_irrefl _) ((ok.dense _).mp used).2).elim

theorem Valid.fresh (ok : Valid x s) (id : Fin m) :
    s.request id = none ↔ ∀ i, x.byIndex i ≠ some id := by
  simpa using not_congr (ok.names id)

theorem Valid.locate (ok : Valid x s) (record : s.request id = some r) :
    ∃ i, x.byIndex i = some id ∧ 0 < i ∧ i < x.next ∧
      ∀ j, x.byIndex j = some id → j = i := by
  obtain ⟨i, h⟩ := (ok.names id).mp (by simp [record])
  exact ⟨i, h, (ok.bounds h).1, (ok.bounds h).2, fun j p => ok.unique j i id p h⟩

theorem Valid.same (ok : Valid x s) (keep : t.request = s.request) : Valid x t :=
  ⟨ok.positive, ok.dense, ok.unique, by rw [keep]; exact ok.names⟩

theorem Valid.push (ok : Valid x s) (free : s.request id = none)
    (write : ∀ j, t.request j = if j = id then some r else s.request j) :
    Valid (append x id) t := by
  have absent := (ok.fresh id).mp free
  constructor
  · exact Nat.succ_pos _
  · intro i
    have pos := ok.positive
    by_cases h : i = x.next
    · simp [append, h, pos]
    · simp [append, h, ok.dense]
      omega
  · intro i j k hi hj
    by_cases a : i = x.next <;> by_cases b : j = x.next
    · exact a.trans b.symm
    · simp [append, a, b] at hi hj
      exact (absent j (hi.symm ▸ hj)).elim
    · simp [append, a, b] at hi hj
      exact (absent i (hj.symm ▸ hi)).elim
    · exact ok.unique i j k (by simpa [append, a] using hi) (by simpa [append, b] using hj)
  · intro j
    rw [write]
    by_cases same : j = id
    · subst j
      exact ⟨fun _ => ⟨x.next, by simp [append]⟩, fun _ => by simp⟩
    simp only [same, ↓reduceIte, ok.names]
    constructor
    · rintro ⟨k, h⟩
      exact ⟨k, by simp [append, Nat.ne_of_lt (ok.bounds h).2, h]⟩
    · rintro ⟨k, h⟩
      by_cases eq : k = x.next
      · simp [append, eq, Ne.symm same] at h
      · exact ⟨k, by simpa [append, eq] using h⟩

theorem preserves (valid : Valid x s) (step : Step c auth s e t) :
    Valid (update x e) t := by
  cases step with
  | request a id q _ fresh _ _ _ _ =>
    exact valid.push (r := ⟨a,q,s.slot + s.delay⟩) fresh (fun _ => rfl)
  | _ => exact valid.same rfl

theorem retained (valid : Valid x s) (atIndex : x.byIndex i = some id) (e : Event n m) :
    (update x e).byIndex i = some id := by
  cases e <;> simp [update, append, Nat.ne_of_lt (valid.bounds atIndex).2, atIndex]

def execute (c : Config n) (auth : Ledger.Admit n) (b : Book n m) (a : Fin n) (call : Call m) :
    Option (Event n m × Book n m) :=
  (VaultExecution.Projection.execute c auth b.state a call).map fun (ev, out) =>
    (ev, ⟨out, update b.index ev⟩)

def commit (c : Config n) (auth : Ledger.Admit n) (b : Book n m) (a : Fin n) (call : Call m) :
    Book n m :=
  ((execute c auth b a call).map Prod.snd).getD b

variable {b d f : Book n m} {a : Fin n} {op : Call m}

theorem projection : execute c auth b a op = some (e, d) ↔
    VaultExecution.Projection.execute c auth b.state a op = some (e, d.state) ∧
    d.index = update b.index e := by
  cases d
  unfold execute
  cases VaultExecution.Projection.execute c auth b.state a op with
  | none => simp
  | some pair =>
    obtain ⟨ev, out⟩ := pair
    simp
    grind

theorem correspondence : execute c auth b a op = some (e, d) ↔
    Records a op e ∧ Step c auth b.state e d.state ∧ d.index = update b.index e := by
  rw [projection, VaultExecution.correspondence, and_assoc]

theorem projected (c : Config n) (auth : Ledger.Admit n) (b : Book n m)
    (a : Fin n) (call : Call m) :
    (commit c auth b a call).state = VaultExecution.commit c auth b.state a call := by
  unfold commit execute VaultExecution.commit
  cases VaultExecution.Projection.execute c auth b.state a call <;> rfl

theorem rejected (fail : execute c auth b a op = none) :
    commit c auth b a op = b ∧ ∀ ev out, Records a op ev → ¬ Step c auth b.state ev out := by
  simp [execute] at fail
  exact ⟨by simp [commit, execute, fail], (VaultExecution.rejected fail).2⟩

theorem occupied (ok : Valid b.index b.state) (found : b.index.byIndex i = some id)
    (c : Config n) (auth : Ledger.Admit n) (a : Fin n) (q : Nat) :
    execute c auth b a (.request id q) = none ∧ commit c auth b a (.request id q) = b := by
  have failed : execute c auth b a (.request id q) = none := by
    obtain ⟨_, hr⟩ := Option.ne_none_iff_exists'.mp ((ok.names id).mpr ⟨i, found⟩)
    simp [execute, VaultExecution.Projection.execute, guard, hr]
  exact ⟨failed, (rejected failed).1⟩

/-- Successful steps and stuttering failures may have different host permissions. -/
inductive Later (c : Config n) : Book n m → Book n m → Prop where
  | refl (b : Book n m) : Later c b b
  | next {b d f : Book n m} {e : Event n m} {auth : Ledger.Admit n}
      (prior : Later c b d) (step : Step c auth d.state e f.state)
      (index : f.index = update d.index e) : Later c b f

theorem Later.call (prior : Later c b d) (auth : Ledger.Admit n) (a : Fin n) (call : Call m) :
    Later c b (commit c auth d a call) := by
  unfold commit
  cases h : execute c auth d a call with
  | none => exact prior
  | some pair =>
    obtain ⟨ev, out⟩ := pair
    obtain ⟨_, step, index⟩ := correspondence.mp h
    exact prior.next step index

theorem Later.accounted (h : Later c b d) : VaultRelease.Later c b.state d.state := by
  induction h with
  | refl => exact .refl _
  | next _ step _ ih => exact ih.next step

theorem Later.valid (h : Later c b d) (ok : Valid b.index b.state) : Valid d.index d.state := by
  induction h with
  | refl => exact ok
  | next _ step index ih => rw [index]; exact preserves ih step

/-- Neither payment nor subsequent appends can move or erase a registered request. -/
theorem Later.saved (h : Later c b d) (ok : Valid b.index b.state)
    (found : b.index.byIndex i = some id) :
    d.index.byIndex i = some id ∧ d.state.request id = b.state.request id ∧
    (b.state.status id = .paid → d.state.status id = .paid) := by
  have old : b.state.request id ≠ none := (ok.names id).mpr ⟨i, found⟩
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp old
  have saved := h.accounted.saved hr
  refine ⟨?_, saved.1.trans hr.symm, saved.2.1⟩
  clear saved hr old r
  induction h with
  | refl => exact found
  | next prior _ index ih => rw [index]; exact retained (prior.valid ok) ih _

theorem Later.sound (h : Later c b d) (ok : Valid b.index b.state)
    (accounted : VaultRelease.Valid c b.state) :
    Valid d.index d.state ∧ VaultRelease.Valid c d.state :=
  ⟨h.valid ok, accounted.later h.accounted⟩

/-- The successful burn fixes both the new position and its immutable amount and due date. -/
theorem appended {q : Nat} (ok : Valid b.index b.state) (funded : Sound c b.state)
    (success : execute c auth b a (.request id q) = some (e, d)) :
    b.state.request id = none ∧ b.index.byIndex b.index.next = none ∧
    d.index.next = b.index.next + 1 ∧ d.index.byIndex b.index.next = some id ∧
    (∀ j, j ≠ b.index.next → d.index.byIndex j = b.index.byIndex j) ∧
    d.state.request id = some ⟨a,q,b.state.slot + b.state.delay⟩ ∧
    d.state.status id = .waiting ∧ d.state.ledger.balance c.share a + q =
      b.state.ledger.balance c.share a ∧ d.state.pending = b.state.pending + q := by
  obtain ⟨record, step, written⟩ := correspondence.mp success
  cases record
  obtain ⟨fresh, _, _, found, waiting, burned, _, _, _, debt⟩ := request_exact funded step
  rw [written]
  exact ⟨fresh, ok.unused, rfl, by simp [update, append],
    fun j h => by simp [update, append, h], found, waiting, burned, debt⟩

theorem no_replay (funded : VaultRelease.Valid c b.state)
    (paid : execute c auth b a (.claim id) = some (e, d))
    (later : Later c d f) (grant : Ledger.Admit n) (actor : Fin n) :
    execute c grant f actor (.claim id) = none ∧ commit c grant f actor (.claim id) = f := by
  have fail := VaultRelease.no_replay funded (projection.mp paid).1 later.accounted grant actor
  simp [commit, execute, fail]

/-- Changing only the order of the directory cannot affect admission or wallet balances. -/
theorem independent (same : b.state = d.state) (c : Config n) (auth : Ledger.Admit n)
    (a : Fin n) (op : Call m) :
    (execute c auth b a op).map (fun p => (p.1, p.2.state)) =
      (execute c auth d a op).map (fun p => (p.1, p.2.state)) ∧
    (commit c auth b a op).state = (commit c auth d a op).state := by
  rw [projected, projected, same]
  unfold execute
  rw [same]
  cases VaultExecution.Projection.execute c auth d.state a op <;> exact ⟨rfl,rfl⟩

end SoraSwap.CodeVaultIndex
