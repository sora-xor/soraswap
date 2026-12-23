/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Ledger

/-!
Integer balance changes in the pool, router and launchpad executor.
The inequalities mirror scripts/pool_balance_clauses.py. The caller can
observe a single row without knowing the pool's private pair or vault.
A different possible explanation at each row does not establish that
the whole ledger has one common explanation.
-/
namespace SoraSwap.PoolChanges

/-- The zero change and either sign of each of three magnitudes.
    Repeated magnitudes and zero-sized legs are permitted. -/
def choices (x y z : Int) := [0,x,-x,y,-y,z,-z]

/-- The two bounds and the three excluded open intervals on each side
    of zero. Endpoints may coincide. -/
def gaps (d low high large : Int) : Prop :=
  (d + large ≥ 0 ∧ d ≤ large) ∧
  (d ≤ 0 ∨ d ≥ low) ∧ (d ≤ low ∨ d ≥ high) ∧ (d ≤ high ∨ d ≥ large) ∧
  (d + 0 ≥ 0 ∨ d + low ≤ 0) ∧ (d + low ≥ 0 ∨ d + high ≤ 0) ∧
  (d + high ≥ 0 ∨ d + large ≤ 0)

def swapChanges (x y d : Int) : Prop :=
  let large := if x ≥ y then x else y
  let small := if x ≥ y then y else x
  let high := if large - small ≥ small then large - small else small
  let low := large - high
  gaps d low high large

def seedChanges (x y d : Int) : Prop :=
  (d ≤ 0 ∨ d = x ∨ d = y ∨ d = x + y) ∧
  (d ≥ 0 ∨ d + x = 0 ∨ d + y = 0 ∨ d + (x + y) = 0)

variable {x y d : Int}

theorem gaps_iff {low high large : Int} (h₀ : 0 ≤ low) (h₁ : low ≤ high) (h₂ : high ≤ large) :
    gaps d low high large ↔ d ∈ choices low high large := by
  simp only [gaps,choices,List.mem_cons,List.not_mem_nil,or_false]
  omega

/-- For a swap the two legs have opposite directions. The third signed
    quantity is their difference, even when output exceeds input. -/
theorem swap_iff (hx : 0 ≤ x) (hy : 0 ≤ y) :
    swapChanges x y d ↔ d ∈ choices x y (x - y) := by
  unfold swapChanges
  split <;> dsimp only <;> split
  all_goals
    rw [gaps_iff (by omega) (by omega) (by omega)]
    simp only [choices,List.mem_cons,List.not_mem_nil,or_false]
    omega

/-- The seed transfers have the same direction. A row matching both
    asset definitions may receive or pay their sum. -/
theorem seed_iff (hx : 0 ≤ x) (hy : 0 ≤ y) :
    seedChanges x y d ↔ d ∈ choices x y (x + y) := by
  simp only [seedChanges,choices,List.mem_cons,List.not_mem_nil,or_false]
  omega

open Ledger (Asset State Op Admit run)
variable {n : Nat}

/-- A single queried account and asset. -/
structure Query (n : Nat) where
  who : Fin n
  coin : Asset

/-- Both legs share the same two parties. For a swap, the second leg
    goes back to the first party. For a seed, both go to the second. -/
structure Pair (n : Nat) where
  src : Fin n
  dst : Fin n
  first : Asset
  second : Asset

def Query.row (r : Query n) (account : Fin n) (asset : Asset) (q : Int) : Int :=
  if r.who = account ∧ r.coin = asset then q else 0

def Query.read (r : Query n) (s : State n) : Int := s.balance r.coin r.who

def swapBalance (r : Query n) (p : Pair n) (x y start : Int) : Int :=
  start - r.row p.src p.first x + r.row p.dst p.first x
    - r.row p.dst p.second y + r.row p.src p.second y

def seedBalance (r : Query n) (p : Pair n) (x y start : Int) : Int :=
  start - r.row p.src p.first x + r.row p.dst p.first x
    - r.row p.src p.second y + r.row p.dst p.second y

variable {r : Query n} {p : Pair n} {start finish : Int}

private theorem opposite (r : Query n) (p : Pair n) (x y start : Int) :
    swapBalance r p x y start = seedBalance r p x (-y) start := by
  have sign (i : Fin n) : r.row i p.second (-y) = -r.row i p.second y := by
    unfold Query.row
    split <;> simp
  rw [swapBalance,seedBalance,sign,sign]
  omega

private theorem signs :
    d ∈ choices x (-y) (x + -y) ↔ d ∈ choices x y (x - y) := by
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false]
  omega

private theorem seed_member (eq : finish = seedBalance r p x y start) :
    finish - start ∈ choices x y (x + y) := by
  subst finish
  by_cases src : r.who = p.src <;> by_cases dst : r.who = p.dst <;>
    by_cases a : r.coin = p.first <;> by_cases b : r.coin = p.second <;>
    simp [seedBalance,Query.row,choices,src,dst,a,b] <;> omega

/-- The row equations imply the generated tests without any distinctness
    condition on the two parties or asset definitions. -/
theorem seed_row (hx : 0 ≤ x) (hy : 0 ≤ y)
    (eq : finish = seedBalance r p x y start) : seedChanges x y (finish - start) := by
  rw [seed_iff hx hy]
  exact seed_member eq

theorem swap_row (hx : 0 ≤ x) (hy : 0 ≤ y)
    (eq : finish = swapBalance r p x y start) : swapChanges x y (finish - start) := by
  rw [swap_iff hx hy,← signs]
  rw [opposite] at eq
  exact seed_member eq

/-- Conversely, each permitted change has a concrete one-row explanation
    if one more account is available. The same parties are used for both
    legs. The nonmatching asset is the successor of the queried asset. -/
private theorem realize {other : Fin n} (ne : r.who ≠ other)
    (ok : finish - start ∈ choices x y (x + y)) :
    ∃ p, finish = seedBalance r p x y start := by
  let i := r.who
  let a := r.coin
  let b := r.coin + 1
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with h | h | h | h | h | h | h
  · refine ⟨⟨other,other,a,a⟩,?_⟩ <;> simp [seedBalance,Query.row,a,ne] <;> omega
  · refine ⟨⟨other,i,a,b⟩,?_⟩ <;> simp [seedBalance,Query.row,a,b,i,ne] <;> omega
  · refine ⟨⟨i,other,a,b⟩,?_⟩ <;> simp [seedBalance,Query.row,a,b,i,ne] <;> omega
  · refine ⟨⟨other,i,b,a⟩,?_⟩ <;> simp [seedBalance,Query.row,a,b,i,ne] <;> omega
  · refine ⟨⟨i,other,b,a⟩,?_⟩ <;> simp [seedBalance,Query.row,a,b,i,ne] <;> omega
  · refine ⟨⟨other,i,a,a⟩,?_⟩ <;> simp [seedBalance,Query.row,a,i,ne] <;> omega
  · refine ⟨⟨i,other,a,a⟩,?_⟩ <;> simp [seedBalance,Query.row,a,i,ne] <;> omega

theorem seed_row_iff {other : Fin n} (ne : r.who ≠ other) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    seedChanges x y (finish - start) ↔ ∃ p, finish = seedBalance r p x y start :=
  ⟨fun test => realize ne ((seed_iff hx hy).mp test),fun ⟨_,eq⟩ => seed_row hx hy eq⟩

theorem swap_row_iff {other : Fin n} (ne : r.who ≠ other) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    swapChanges x y (finish - start) ↔ ∃ p, finish = swapBalance r p x y start := by
  constructor
  · intro test
    obtain ⟨pair,eq⟩ := realize ne (signs.mpr ((swap_iff hx hy).mp test))
    exact ⟨pair,by rw [opposite]; exact eq⟩
  · exact fun ⟨_,eq⟩ => swap_row hx hy eq

/-- The router stages input, invokes the pool, then returns output.
    All pool and caller identifiers may coincide or differ. -/
def routerBalance (r : Query n) (outer pool : Pair n) (x y start : Int) : Int :=
  swapBalance r pool x y (start - r.row outer.src outer.first x + r.row outer.dst outer.first x)
    - r.row outer.dst outer.second y + r.row outer.src outer.second y

/-- The executor stages both factory deposits before invoking the pool. -/
def executorBalance (r : Query n) (outer pool : Pair n) (x y start : Int) : Int :=
  seedBalance r pool x y (seedBalance r outer x y start)

def routerResidual (r : Query n) (outer : Pair n) (x y d : Int) : Int :=
  d + r.row outer.src outer.first x - r.row outer.dst outer.first x
    + r.row outer.dst outer.second y - r.row outer.src outer.second y

def executorResidual (r : Query n) (outer : Pair n) (x y d : Int) : Int :=
  d + r.row outer.src outer.first x - r.row outer.dst outer.first x
    + r.row outer.src outer.second y - r.row outer.dst outer.second y

variable {outer pool : Pair n}

theorem router_cancel :
    finish = routerBalance r outer pool x y start ↔
    routerResidual r outer x y (finish - start) = swapBalance r pool x y 0 := by
  unfold routerBalance routerResidual swapBalance
  omega

theorem executor_cancel :
    finish = executorBalance r outer pool x y start ↔
    executorResidual r outer x y (finish - start) = seedBalance r pool x y 0 := by
  unfold executorBalance executorResidual seedBalance
  omega

theorem router (hx : 0 ≤ x) (hy : 0 ≤ y)
    (eq : finish = routerBalance r outer pool x y start) :
    swapChanges x y (routerResidual r outer x y (finish - start)) := by
  simpa only [Int.sub_zero] using swap_row hx hy (router_cancel.mp eq)

theorem executor (hx : 0 ≤ x) (hy : 0 ≤ y)
    (eq : finish = executorBalance r outer pool x y start) :
    seedChanges x y (executorResidual r outer x y (finish - start)) := by
  simpa only [Int.sub_zero] using seed_row hx hy (executor_cancel.mp eq)

/-- One-row completeness concerns the equations. It does not assert
    sufficient funds, permissions or consistency across different rows. -/
theorem router_iff {other : Fin n} (ne : r.who ≠ other) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    swapChanges x y (routerResidual r outer x y (finish - start)) ↔
      ∃ hidden, finish = routerBalance r outer hidden x y start := by
  simpa only [Int.sub_zero,← router_cancel] using
    swap_row_iff (start := 0) (finish := routerResidual r outer x y (finish - start)) ne hx hy

theorem executor_iff {other : Fin n} (ne : r.who ≠ other) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    seedChanges x y (executorResidual r outer x y (finish - start)) ↔
      ∃ hidden, finish = executorBalance r outer hidden x y start := by
  simpa only [Int.sub_zero,← executor_cancel] using
    seed_row_iff (start := 0) (finish := executorResidual r outer x y (finish - start)) ne hx hy

variable {auth : Admit n} {s t : State n} {u w : Nat}

private theorem moved (r : Query n) {a : Asset} {i j : Fin n}
    (ok : Ledger.step auth s ⟨a,.transfer i j u⟩ = some t) :
    r.read t = r.read s - r.row i a u + r.row j a u := by
  by_cases asset : r.coin = a
  · have eq := ((Ledger.exact_step ok).2.1 r.who).2
    have matchRow (k : Fin n) : r.row k a u = ((if r.who = k then u else 0 : Nat) : Int) := by
      by_cases hit : r.who = k <;> simp [Query.row,asset,hit]
    simp only [Ledger.debit,Ledger.credit] at eq
    simp only [Query.read,asset,matchRow]
    omega
  · simp [Query.row,Query.read,asset,(Ledger.frame ok r.coin asset).2.2]

def routerOps (outer pool : Pair n) (u w : Nat) : List (Op n) :=
  [⟨outer.first,.transfer outer.src outer.dst u⟩,⟨pool.first,.transfer pool.src pool.dst u⟩,
   ⟨pool.second,.transfer pool.dst pool.src w⟩,⟨outer.second,.transfer outer.dst outer.src w⟩]

def executorOps (outer pool : Pair n) (u w : Nat) : List (Op n) :=
  [⟨outer.first,.transfer outer.src outer.dst u⟩,⟨outer.second,.transfer outer.src outer.dst w⟩,
   ⟨pool.first,.transfer pool.src pool.dst u⟩,⟨pool.second,.transfer pool.src pool.dst w⟩]

theorem router_paid (ok : run auth s (routerOps outer pool u w) = some t) (r : Query n) :
    r.read t = routerBalance r outer pool u w (r.read s) ∧
    swapChanges u w (routerResidual r outer u w (r.read t - r.read s)) := by
  simp only [routerOps,run,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,one,_,two,_,three,_,four,rfl⟩ := ok
  have eq := moved r four
  rw [moved r three,moved r two,moved r one] at eq
  exact ⟨eq,router (Int.natCast_nonneg _) (Int.natCast_nonneg _) (pool := pool) eq⟩

theorem executor_paid (ok : run auth s (executorOps outer pool u w) = some t) (r : Query n) :
    r.read t = executorBalance r outer pool u w (r.read s) ∧
    seedChanges u w (executorResidual r outer u w (r.read t - r.read s)) := by
  simp only [executorOps,run,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,one,_,two,_,three,_,four,rfl⟩ := ok
  have eq := moved r four
  rw [moved r three,moved r two,moved r one] at eq
  exact ⟨eq,executor (Int.natCast_nonneg _) (Int.natCast_nonneg _) (pool := pool) eq⟩

/-- A single balance can change by at most the sum of the two deposits
    at each of the two contracts, for a seed or a routed swap. -/
def bounded (x y d : Int) : Prop :=
  d + (x + y + x + y) ≥ 0 ∧ d ≤ x + y + x + y

/-- Both sides of the router boundary contribute at most one input and
    one output. The hook can use this even without the router's private pair. -/
theorem router_bound (hx : 0 ≤ x) (hy : 0 ≤ y)
    (eq : finish = routerBalance r outer pool x y start) :
    bounded x y (finish - start) := by
  have hit (i : Fin n) (a : Asset) (q : Int) (pos : 0 ≤ q) :
      0 ≤ r.row i a q ∧ r.row i a q ≤ q := by
    unfold Query.row
    split <;> omega
  have a := hit outer.src outer.first x hx
  have b := hit outer.dst outer.first x hx
  have c := hit outer.dst outer.second y hy
  have e := hit outer.src outer.second y hy
  have change := (swap_iff hx hy).mp (router hx hy eq)
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false,routerResidual] at change
  unfold bounded
  omega

/-- Per-row observations at the slice boundary. In a fill the input and
    output are the increments of the order's execution counters. Remaining
    input decreases by the same amount. A skip changes no balance. -/
inductive Scan (start : Int) : Int → Int → Int → Prop where
  | empty : Scan start start 0 0
  | skip {before after totalIn totalOut : Int}
      (prior : Scan start before totalIn totalOut)
      (unchanged : after = before) : Scan start after totalIn totalOut
  | fill {before after totalIn totalOut amount input output remaining : Int}
      (prior : Scan start before totalIn totalOut)
      (recorded : input = amount ∧ output > 0 ∧ remaining + amount = 0)
      (change : bounded amount output (after - before)) :
      Scan start after (totalIn + input) (totalOut + output)

/-- Compose any finite sequence of the proved slice postconditions.
    No common direction or distinct order identifiers are required. -/
theorem tick_bound (scan : Scan start finish x y) :
    bounded x y (finish - start) ∧ (y = 0 → finish = start) ∧ 0 ≤ y := by
  induction scan with
  | empty => simp [bounded]
  | skip _ eq ih => rw [eq]; exact ih
  | fill _ recorded change ih =>
    unfold bounded at *
    omega

theorem executor_bound (hx : 0 ≤ x) (hy : 0 ≤ y)
    (eq : finish = executorBalance r outer pool x y start) :
    bounded x y (finish - start) := by
  have first := seed_row (r := r) (p := outer) (start := start) hx hy rfl
  unfold executorBalance at eq
  have second := seed_row hx hy eq
  unfold seedChanges at first second
  unfold bounded
  omega

/-- The factor of two is necessary for the unrestricted row equations.
    The caller cannot assume that the two private configurations agree. -/
theorem bound_attained {other : Fin n} (ne : r.who ≠ other) :
    ∃ a b, executorBalance r a b x y start - start = x + y + x + y := by
  let both : Pair n := ⟨other,r.who,r.coin,r.coin⟩
  refine ⟨both,both,?_⟩
  simp [executorBalance,seedBalance,Query.row,both,ne]
  omega

structure Sale (n : Nat) where
  actor : Fin n
  factory : Fin n
  treasury : Fin n
  payment : Asset
  inventory : Asset

def factoryResidual (r : Query n) (c : Sale n) (top proceeds d : Int) : Int :=
  d + r.row c.actor c.inventory top - r.row c.factory c.inventory top
    + r.row c.factory c.payment proceeds - r.row c.treasury c.payment proceeds

def leg (a : Asset) (i j : Fin n) (q : Nat) : List (Op n) :=
  if q > 0 then [⟨a,.transfer i j q⟩] else []

/-- For seed_liquidity use top = 0. Finalization can add inventory.
    Both methods release the remaining proceeds after the nested call. -/
def factoryOps (c : Sale n) (outer pool : Pair n) (u w top proceeds : Nat) : List (Op n) :=
  leg c.inventory c.actor c.factory top ++ executorOps outer pool u w ++
  leg c.payment c.factory c.treasury proceeds

private theorem splitPaid {l h : List (Op n)} (ok : run auth s (l ++ h) = some t) :
    ∃ m, run auth s l = some m ∧ run auth m h = some t := by
  induction l generalizing s with
  | nil => exact ⟨s,rfl,ok⟩
  | cons a l ih =>
    simp only [List.cons_append,run,Option.bind_eq_some_iff] at ok
    obtain ⟨b,step,rest⟩ := ok
    obtain ⟨m,left,right⟩ := ih rest
    exact ⟨m,by simp [run,step,left],right⟩

private theorem leg_paid {a : Asset} {i j : Fin n} (r : Query n)
    (ok : run auth s (leg a i j u) = some t) :
    r.read t = r.read s - r.row i a u + r.row j a u := by
  unfold leg at ok
  split at ok
  · simp only [run,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨_,step,rfl⟩ := ok
    exact moved r step
  · have zero : u = 0 := by omega
    simp only [run,Option.some.injEq] at ok
    simp [ok,zero,Query.row]

variable {c : Sale n} {top proceeds : Nat}

/-- Cancel exactly the optional top-up and treasury release. Both the exact
    equation and the weaker portable bound hold on every committed row. -/
theorem factory_paid
    (ok : run auth s (factoryOps c outer pool u w top proceeds) = some t) (r : Query n) :
    let d := factoryResidual r c top proceeds (r.read t - r.read s)
    d = executorBalance r outer pool u w 0 ∧ bounded u w d := by
  obtain ⟨b,staged,release⟩ := splitPaid ok
  obtain ⟨a,fund,seed⟩ := splitPaid staged
  have eq := (executor_paid seed r).1
  have h : factoryResidual r c top proceeds (r.read t - r.read s) = r.read b - r.read a := by
    rw [factoryResidual,leg_paid r release,leg_paid r fund]
    omega
  dsimp only
  rw [h]
  refine ⟨?_,executor_bound (Int.natCast_nonneg _) (Int.natCast_nonneg _) eq⟩
  unfold executorBalance seedBalance at eq ⊢
  omega

/-- In a configured chain the intermediate account cancels. The caller's
    two seed debits go to the vault, including when queried parties alias. -/
theorem factory_configured
    (ok : run auth s (factoryOps c outer pool u w top proceeds) = some t) (r : Query n)
    (fromFactory : outer.src = c.factory) (relay : outer.dst = pool.src)
    (pay : outer.first = c.payment) (inv : outer.second = c.inventory)
    (pay' : pool.first = c.payment) (inv' : pool.second = c.inventory) :
    factoryResidual r c top proceeds (r.read t - r.read s) =
      seedBalance r ⟨c.factory,pool.dst,c.payment,c.inventory⟩ u w 0 := by
  rw [(factory_paid ok r).1]
  simp only [executorBalance,seedBalance,fromFactory,relay,pay,inv,pay',inv']
  omega

end SoraSwap.PoolChanges
