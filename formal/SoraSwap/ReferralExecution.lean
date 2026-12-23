/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Ledger
import SoraSwap.Pricing

/-!
ReferralRegistry with arbitrary finite accounts and names. Quantities are
nonnegative integers at scale 28. Assume faithful reads, authenticated
roles, stable reward precision, representable arithmetic and atomic ledger
actions. The treasury's initial balance is independent of the registry.
-/
namespace SoraSwap.ReferralExecution
open Ledger

variable {n m : Nat}

structure Config (n : Nat) where
  asset : Asset
  treasury : Fin n
  threshold : Nat
  direct : Nat
  parent : Nat
  tick : Nat

def valid (c : Config n) :=
  0 < c.threshold ∧ c.direct ≤ 10000 ∧ c.parent ≤ 10000 ∧ c.direct + c.parent = 10000 ∧ 0 < c.tick

structure Member (n m : Nat) where
  owner : Option (Fin n)
  parent : Option (Fin m)
  pending : Nat
  earned : Nat
  paid : Nat
  count : Nat
  deriving DecidableEq

abbrev Book (n m : Nat) := Fin m → Member n m

structure Registry (n m : Nat) where
  ledger : Ledger.State n
  book : Book n m

def blank : Member n m := ⟨none, none, 0, 0, 0, 0⟩

def initial (l : Ledger.State n) (m : Nat) : Registry n m := ⟨l, fun _ => blank⟩

def put (b : Book n m) (i : Fin m) (x : Member n m) : Book n m :=
  fun j => if j = i then x else b j

def creditTo (b : Book n m) (i : Fin m) (q : Nat) : Book n m :=
  if 0 < q then put b i { b i with pending := (b i).pending + q, earned := (b i).earned + q }
  else b

def split (c : Config n) (amount : Nat) := Pricing.down (amount * c.direct) 10000 c.tick

def allocate (c : Config n) (b : Book n m) (i : Fin m) (q : Nat) : Book n m :=
  match (b i).parent with
  | none => creditTo b i q
  | some p => creditTo (creditTo b i (split c q)) p (q - split c q)

def cleared (x : Member n m) :=
  { x with pending := 0, paid := x.paid + x.pending, count := x.count + 1 }

inductive Call (m : Nat) where
  | bind (parent : Option (Fin m))
  | accrue (amount : Nat) (definitionFound : Bool)
  | claim

def parentOK (b : Book n m) (i : Fin m) : Option (Fin m) → Bool
  | none => true
  | some p => decide (i ≠ p) && (b p).owner.isSome

def execute (c : Config n) (auth : Admit n) (s : Registry n m) (i : Fin m) (actor : Fin n) :
    Call m → Option (Registry n m)
  | .bind p =>
    if (s.book i).owner = none ∧ parentOK s.book i p then
      some ⟨s.ledger, put s.book i { (blank : Member n m) with owner := some actor, parent := p }⟩
    else none
  | .accrue q found =>
    if (s.book i).owner.isSome ∧ 0 < q ∧ found ∧ c.tick ∣ q ∧ actor ≠ c.treasury then
      (step auth s.ledger ⟨c.asset, .transfer actor c.treasury q⟩).map
        fun l => ⟨l, allocate c s.book i q⟩
    else none
  | .claim =>
    let x := s.book i
    if x.owner = some actor ∧ 0 < x.pending ∧ c.threshold ≤ x.pending ∧ c.treasury ≠ actor then
      (step auth s.ledger ⟨c.asset, .transfer c.treasury actor x.pending⟩).map
        fun l => ⟨l, put s.book i (cleared x)⟩
    else none

def applyCall (c : Config n) (auth : Admit n) (s : Registry n m) (i : Fin m) (actor : Fin n)
    (call : Call m) := (execute c auth s i actor call).getD s

def due (b : Book n m) := ((List.finRange m).map fun i => (b i).pending).sum

structure Rows (c : Config n) (b : Book n m) : Prop where
  absent : ∀ i, (b i).owner = none → b i = blank
  parent : ∀ i, parentOK b i (b i).parent
  exact : ∀ i, (b i).earned = (b i).pending + (b i).paid
  aligned : ∀ i, c.tick ∣ (b i).pending

structure Sound (c : Config n) (base : Nat) (s : Registry n m) : Prop where
  rows : Rows c s.book
  backed : Backed s.ledger
  custody : s.ledger.balance c.asset c.treasury = base + due s.book

def Fixed (a b : Book n m) :=
  ∀ i, (a i).owner.isSome → (b i).owner = (a i).owner ∧ (b i).parent = (a i).parent

variable {c : Config n} {base q : Nat} {s t : Registry n m} {i p : Fin m}
  {auth : Admit n} {actor : Fin n} {b : Book n m} {call : Call m}

theorem started {l : Ledger.State n} (m : Nat) (safe : Backed l) :
    Sound c (l.balance c.asset c.treasury) (initial l m) := by
  refine ⟨⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => Nat.dvd_zero _⟩, safe, ?_⟩
  have zero (xs : List (Fin m)) : (xs.map (fun _ => 0 : Fin m → Nat)).sum = 0 := by
    induction xs <;> simp_all
  simp [due, initial, blank, zero]

theorem Fixed.trans {a b d : Book n m} (f : Fixed a b) (g : Fixed b d) : Fixed a d := by
  intro i h
  obtain ⟨o, p⟩ := f i h
  obtain ⟨u, v⟩ := g i (o.symm ▸ h)
  exact ⟨u.trans o, v.trans p⟩

theorem total_put (b : Book n m) (i : Fin m) (x : Member n m) :
    due (put b i x) + (b i).pending = due b + x.pending := by
  have sums := Ledger.sum_change (fun j => (put b i x j).pending) (fun j => (b j).pending)
    i (by intro j h; simp [put, h]) _ (List.nodup_finRange m) (List.mem_finRange i)
  simpa [due, put] using sums

private theorem replace (h : Rows c b) (x : Member n m)
    (bound : x.owner.isSome) (parent : parentOK b i x.parent)
    (keep : (b i).owner.isSome → x.owner = (b i).owner ∧ x.parent = (b i).parent)
    (exact : x.earned = x.pending + x.paid) (aligned : c.tick ∣ x.pending) :
    Rows c (put b i x) ∧ Fixed b (put b i x) := by
  have fixed : Fixed b (put b i x) := by
    intro j present
    by_cases same : j = i
    · subst j; simpa [put] using keep present
    · simp [put, same]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fixed⟩
  · intro j empty
    by_cases same : j = i
    · subst j; simp [put] at empty; simp [empty] at bound
    · simp [put, same] at empty ⊢; exact h.absent _ empty
  · intro j
    have earlier : parentOK b j (put b i x j).parent := by
      by_cases same : j = i
      · subst j; simpa [put] using parent
      · simpa [put, same] using h.parent j
    cases pp : (put b i x j).parent with
    | none => rfl
    | some k =>
      simp only [pp, parentOK, Bool.and_eq_true] at earlier ⊢
      exact ⟨earlier.1, by rw [(fixed k earlier.2).1]; exact earlier.2⟩
  · intro j
    by_cases same : j = i
    · simpa [put, same] using exact
    · simpa [put, same] using h.exact j
  · intro j
    by_cases same : j = i
    · simpa [put, same] using aligned
    · simpa [put, same] using h.aligned j

theorem credit (h : Rows c b) (present : (b i).owner.isSome) (aligned : c.tick ∣ q) :
    Rows c (creditTo b i q) ∧ Fixed b (creditTo b i q) ∧
    due (creditTo b i q) = due b + q := by
  unfold creditTo
  split
  · let x := { b i with pending := (b i).pending + q, earned := (b i).earned + q }
    have good : x.earned = x.pending + x.paid := by
      dsimp [x]
      rw [h.exact i]
      omega
    obtain ⟨rows, fixed⟩ := replace h x present (h.parent i) (fun _ => ⟨rfl, rfl⟩)
      good (Nat.dvd_add (h.aligned i) aligned)
    refine ⟨rows, fixed, ?_⟩
    have change := total_put b i x
    change due (put b i x) = due b + q
    change due (put b i x) + (b i).pending = due b + ((b i).pending + q) at change
    omega
  · exact ⟨h, fun _ _ => ⟨rfl, rfl⟩, by omega⟩

theorem distribution (cfg : valid c) (h : Rows c b) (present : (b i).owner.isSome)
    (aligned : c.tick ∣ q) :
    Rows c (allocate c b i q) ∧ Fixed b (allocate c b i q) ∧
    due (allocate c b i q) = due b + q := by
  unfold allocate
  cases hp : (b i).parent with
  | none => exact credit h present aligned
  | some k =>
    have parent := h.parent i
    simp [hp, parentOK] at parent
    obtain ⟨_, sum, direct, rest⟩ := Pricing.split_bps q c.direct c.tick cfg.2.1 cfg.2.2.2.2 aligned
    obtain ⟨rows, f, first⟩ := credit h present direct
    obtain ⟨rows', g, second⟩ := credit rows (i := k) (by
      rw [(f k parent.2).1]
      exact parent.2) rest
    refine ⟨rows', f.trans g, ?_⟩
    dsimp [split]
    omega

theorem credited (b : Book n m) (i : Fin m) (amount : Nat) :
    (creditTo b i amount i).pending = (b i).pending + amount := by
  unfold creditTo
  split
  · simp [put]
  · omega

theorem unaffected (b : Book n m) (i j : Fin m) (amount : Nat) (away : j ≠ i) :
    creditTo b i amount j = b j := by
  unfold creditTo
  split <;> simp [put, away]

theorem solo (noParent : (b i).parent = none) :
    (allocate c b i q i).pending = (b i).pending + q ∧
    ∀ j, j ≠ i → allocate c b i q j = b j := by
  simp only [allocate, noParent]
  exact ⟨credited .., fun j away => unaffected _ _ _ _ away⟩

/-- The residual belongs only to the direct parent, including the last
    partial tick. The two names need not have distinct owners. -/
theorem divided (cfg : valid c) (h : Rows c b) (hp : (b i).parent = some p) :
    let out := allocate c b i q
    let share := split c q
    i ≠ p ∧ (out i).pending = (b i).pending + share ∧
    (out p).pending = (b p).pending + (q - share) ∧
    share * 10000 ≤ q * c.direct ∧ q * c.direct < (share + c.tick) * 10000 ∧
    ∀ j, j ≠ i → j ≠ p → out j = b j := by
  have distinct := h.parent i
  simp [hp, parentOK] at distinct
  have floor := Pricing.floor_spec (q * c.direct) 10000 c.tick (by decide) cfg.2.2.2.2
  dsimp only
  refine ⟨distinct.1, ?_, ?_, floor.1, floor.2.1, ?_⟩
  · simp only [allocate, hp]
    rw [unaffected _ _ _ _ distinct.1, credited]
  · simp only [allocate, hp]
    rw [credited, unaffected _ _ _ _ (Ne.symm distinct.1)]
  · intro j hi hparent
    simp only [allocate, hp]
    rw [unaffected _ _ _ _ hparent, unaffected _ _ _ _ hi]

theorem accrued {found : Bool} (ok : execute c auth s i actor (.accrue q found) = some t) :
    (s.book i).owner.isSome ∧ 0 < q ∧ found ∧ c.tick ∣ q ∧ actor ≠ c.treasury ∧
    step auth s.ledger ⟨c.asset, .transfer actor c.treasury q⟩ = some t.ledger ∧
    t.book = allocate c s.book i q := by
  rw [execute] at ok
  split at ok
  · rename_i ready
    obtain ⟨l, moved, rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨ready.1, ready.2.1, ready.2.2.1, ready.2.2.2.1, ready.2.2.2.2, moved, rfl⟩
  · contradiction

theorem claimed (ok : execute c auth s i actor .claim = some t) :
    (s.book i).owner = some actor ∧ 0 < (s.book i).pending ∧ c.threshold ≤ (s.book i).pending ∧
    c.treasury ≠ actor ∧ step auth s.ledger
      ⟨c.asset, .transfer c.treasury actor (s.book i).pending⟩ = some t.ledger ∧
    t.book = put s.book i (cleared (s.book i)) := by
  simp only [execute] at ok
  split at ok
  · rename_i ready
    obtain ⟨l, moved, rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨ready.1, ready.2.1, ready.2.2.1, ready.2.2.2, moved, rfl⟩
  · contradiction

theorem no_repeat (ok : execute c auth s i actor .claim = some t) (other : Fin n)
    (policy : Admit n) : execute c policy t i other .claim = none := by
  have eq := (claimed ok).2.2.2.2.2
  simp [execute, eq, put, cleared]

theorem treasury_cannot_claim (own : (s.book i).owner = some c.treasury) :
    execute c auth s i actor .claim = none := by
  cases h : execute c auth s i actor .claim with
  | none => rfl
  | some t =>
    obtain ⟨owner, _, _, separate, _⟩ := claimed h
    exact False.elim (separate (Option.some.inj (own.symm.trans owner)))

private theorem same_supply {a : Asset} {u v : Fin n} {l out : Ledger.State n}
    (move : step auth l ⟨a, .transfer u v q⟩ = some out) : out.supply = l.supply := by
  funext asset
  by_cases same : asset = a
  · subst asset; simpa [destroyed, issued] using (exact_step move).2.2
  · exact (frame move asset same).2.1

theorem preserves (cfg : valid c) (safe : Sound c base s)
    (ok : execute c auth s i actor call = some t) :
    Sound c base t ∧ Fixed s.book t.book ∧ t.ledger.supply = s.ledger.supply := by
  have cash := safe.custody
  cases call with
  | bind p =>
    rw [execute] at ok
    split at ok
    · rename_i conditions
      cases ok
      let x : Member n m := { (blank : Member n m) with owner := some actor, parent := p }
      obtain ⟨rows, f⟩ := replace safe.rows x rfl conditions.2
        (by simp [conditions.1]) rfl (Nat.dvd_zero _)
      refine ⟨⟨rows, safe.backed, ?_⟩, f, rfl⟩
      have sum := total_put s.book i x
      rw [safe.rows.absent i conditions.1] at sum
      change _ = base + due (put s.book i x)
      simpa [x, blank] using cash.trans (congrArg (base + ·) (by simpa [x, blank] using sum.symm :
        due s.book = due (put s.book i x)))
    · contradiction
  | accrue q found =>
    obtain ⟨bound, _, _, precise, apart, moved, book⟩ := accrued ok
    obtain ⟨rows, f, sum⟩ := distribution cfg safe.rows bound precise
    have balance := ((exact_step moved).2.1 c.treasury).2
    simp [debit, Ledger.credit, Ne.symm apart] at balance
    refine ⟨⟨book.symm ▸ rows, Ledger.preserves moved safe.backed, ?_⟩, book.symm ▸ f, same_supply moved⟩
    rw [book, sum]
    omega
  | claim =>
    obtain ⟨owner, _, _, apart, moved, book⟩ := claimed ok
    have balanced := safe.rows.exact i
    obtain ⟨rows, f⟩ := replace safe.rows (i := i) (cleared (s.book i))
      (by simp [cleared, owner]) (safe.rows.parent i) (fun _ => ⟨rfl, rfl⟩)
      (by simp [cleared]; omega) (Nat.dvd_zero _)
    have balance := ((exact_step moved).2.1 c.treasury).2
    simp [debit, Ledger.credit, apart] at balance
    have sum := total_put s.book i (cleared (s.book i))
    simp only [show (cleared (s.book i)).pending = 0 from rfl] at sum
    refine ⟨⟨book.symm ▸ rows, Ledger.preserves moved safe.backed, ?_⟩, book.symm ▸ f, same_supply moved⟩
    rw [book]
    omega

inductive History (c : Config n) (s : Registry n m) : Registry n m → Prop where
  | start : History c s s
  | next {t : Registry n m} (prior : History c s t) (policy : Admit n) (key : Fin m)
      (who : Fin n) (input : Call m) : History c s (applyCall c policy t key who input)

theorem accounting (cfg : valid c) (safe : Sound c base s) (calls : History c s t) :
    Sound c base t ∧ Fixed s.book t.book ∧ t.ledger.supply = s.ledger.supply := by
  induction calls with
  | start => exact ⟨safe, fun _ _ => ⟨rfl, rfl⟩, rfl⟩
  | @next u _ policy key who input ih =>
    unfold applyCall
    cases h : execute c policy u key who input with
    | none => exact ih
    | some out =>
      obtain ⟨ok, f, unchanged⟩ := preserves cfg ih.1 h
      exact ⟨ok, ih.2.1.trans f, unchanged.trans ih.2.2⟩

theorem rollback (h : execute c auth s i actor call = none) :
    applyCall c auth s i actor call = s := by simp [applyCall, h]

theorem precision (tick amount : Nat) :
    Pricing.down amount 1 tick = amount ↔ tick ∣ amount := by
  simp only [Pricing.down, Nat.mul_one]
  constructor
  · intro eq
    exact ⟨amount / tick, by rw [Nat.mul_comm]; exact eq.symm⟩
  · exact Nat.div_mul_cancel

/-- In any later successful claim against the same name, the amount
    earned over its lifetime must have increased since the last claim. -/
theorem fresh_credit {u v : Registry n m} {other : Fin n} {policy : Admit n}
    (cfg : valid c) (safe : Sound c base s)
    (first : execute c auth s i actor .claim = some t) (more : History c t u)
    (next : execute c policy u i other .claim = some v) :
    (t.book i).earned < (u.book i).earned := by
  have nondecreasing {x y : Registry n m} (calls : History c x y)
      (start : (x.book i).owner.isSome) : (x.book i).paid ≤ (y.book i).paid ∧ (y.book i).owner.isSome := by
    have unchanged (b : Book n m) (j : Fin m) (q : Nat) :
        (creditTo b j q i).paid = (b i).paid ∧ (creditTo b j q i).owner = (b i).owner := by
      unfold creditTo
      split
      · by_cases eq : i = j <;> simp [put, eq]
      · exact ⟨rfl, rfl⟩
    induction calls with
    | start => exact ⟨Nat.le_refl _, start⟩
    | @next u _ adm j who input ih =>
      unfold applyCall
      cases h : execute c adm u j who input with
      | none => exact ih
      | some out =>
        simp only [Option.getD_some]
        cases input with
        | bind p =>
          simp only [execute] at h
          split at h
          · rename_i fresh
            cases h
            have away : i ≠ j := by
              intro same
              subst j
              simp [fresh.1] at ih
            simpa [put, away] using ih
          · contradiction
        | accrue q found =>
          obtain ⟨_, _, _, _, _, _, book⟩ := accrued h
          rw [book, allocate]
          cases hp : (u.book j).parent <;> simp only
          · rw [(unchanged ..).1, (unchanged ..).2]
            exact ih
          · rw [(unchanged ..).1, (unchanged ..).2, (unchanged ..).1, (unchanged ..).2]
            exact ih
        | claim =>
          obtain ⟨_, _, _, _, _, book⟩ := claimed h
          rw [book]
          by_cases same : i = j
          · subst j
            exact ⟨by simp [put, cleared]; exact Nat.le_trans ih.1 (Nat.le_add_right ..),
                   by simpa [put, cleared] using ih.2⟩
          · simpa [put, same] using ih
  obtain ⟨owner, _, _, _, _, book⟩ := claimed first
  have prior := (preserves cfg safe first).1
  have clearedAll : (t.book i).earned = (t.book i).paid := by
    rw [prior.rows.exact i]
    simp [book, put, cleared]
  have paid := (nondecreasing more (by simp [book, put, cleared, owner])).1
  have positive := (claimed next).2.1
  rw [clearedAll, (accounting cfg prior more).1.rows.exact i]
  omega

/-- A strict rank witnesses that following any parent link goes to an
    earlier registration. Rank is ghost state, independent of name order. -/
def Ranked (b : Book n m) :=
  ∃ rank : Fin m → Nat, ∃ upper : Nat, (∀ i, rank i < upper) ∧
    ∀ i p, (b i).parent = some p → rank p < rank i

private theorem Ranked.keep {a b : Book n m} (h : Ranked a)
    (same : ∀ i, (b i).parent = (a i).parent) : Ranked b := by
  obtain ⟨r, n, bound, less⟩ := h
  exact ⟨r, n, bound, fun i p hp => less i p ((same i).symm.trans hp)⟩

private theorem Ranked.add (h : Ranked b) (rows : Rows c b)
    (fresh : (b i).owner = none) {parent : Option (Fin m)} (legal : parentOK b i parent) :
    Ranked (put b i { (blank : Member n m) with owner := some actor, parent := parent }) := by
  obtain ⟨rank, upper, bound, less⟩ := h
  refine ⟨fun j => if j = i then upper else rank j, upper + 1,
    fun j => by have := bound j; dsimp; split <;> omega, ?_⟩
  intro j p hp
  by_cases same : j = i
  · subst j
    simp [put] at hp
    simp [hp, parentOK] at legal
    simpa [Ne.symm legal.1] using bound p
  · simp [put, same] at hp
    have away : p ≠ i := by
      intro eq
      subst p
      have old := rows.parent j
      simp [parentOK, hp, fresh] at old
    simpa [same, away] using less j p hp

theorem acyclic (cfg : valid c) (l : Ledger.State n) (safe : Backed l)
    (calls : History c (initial l m) t) : Ranked t.book := by
  have stable (b : Book n m) (j k : Fin m) (q : Nat) :
      (creditTo b j q k).parent = (b k).parent := by
    unfold creditTo
    split
    · by_cases eq : k = j <;> simp [put, eq]
    · rfl
  induction calls with
  | start => exact ⟨fun _ => 0, 1, fun _ => Nat.zero_lt_one, by simp [initial, blank]⟩
  | @next u prior policy key who input ih =>
    unfold applyCall
    cases h : execute c policy u key who input with
    | none => exact ih
    | some out =>
      simp only [Option.getD_some]
      cases input with
      | bind parent =>
        simp only [execute] at h
        split at h
        · rename_i cond
          cases h
          exact ih.add (accounting cfg (started m safe) prior).1.rows cond.1 cond.2
        · contradiction
      | accrue q found =>
        apply ih.keep
        intro j
        rw [(accrued h).2.2.2.2.2.2, allocate]
        cases (u.book key).parent <;> simp only [stable]
      | claim =>
        apply ih.keep
        intro j
        rw [(claimed h).2.2.2.2.2]
        by_cases eq : j = key <;> simp [put, cleared, eq]

end SoraSwap.ReferralExecution
