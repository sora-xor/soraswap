import SoraSwap.Ledger

/-!
SoraSwap accounting for `lock_to_remote` and `finalize_inbound` in
`contracts/bridge/sccp_bridge.ko`. Arbitrarily many routes can share an asset
key. Different keys can name the same ledger asset. Each call samples current
route flags, guardian pauses and proof authority. Assume a correctly initialized
registry with immutable bindings, a positive remote domain on active routes,
authenticated authorities and AssetOps permissions, representable quantities
and nonces, and atomic effects under Ledger.step. Only successful settlements
change the accounting state. A message ID is a contract Name, modeled by Nat.

The contract trusts the proof authority to authenticate remote facts and use
a canonical, unique message name. This proof covers the bridge's own maps and
ledger effects. The native SCCP adapter remains blocked. Native XOR settlement
uses a separate route escrow. End-to-end uniqueness across those two escrows
requires a governed binding and is outside this model.
-/

namespace SoraSwap.Settlement

variable {n : Nat}

abbrev Key := Nat
abbrev Route := Nat

structure Registry (n : Nat) where
  key : Route → Key
  asset : Key → Ledger.Asset
  vault : Key → Fin n
  homeDomain : Key → Nat

structure Controls (n : Nat) where
  registered : Route → Bool
  enabled : Route → Bool
  paused : Ledger.Asset → Bool
  proofAuthority : Fin n

inductive Direction (n : Nat) where
  | send (sender : Fin n) (remoteRecipient : Nat)
  | receive (caller recipient : Fin n)

structure Call (n : Nat) where
  route : Route
  id : Nat
  amount : Nat
  direction : Direction n

def Call.outgoing (e : Call n) : Bool :=
  match e.direction with
  | .send .. => true
  | .receive .. => false

structure Outbound (n : Nat) where
  route : Route
  sender : Fin n
  recipient : Nat
  amount : Nat
  nonce : Nat

structure State (n : Nat) where
  ledger : Ledger.State n
  locked : Key → Nat
  nextNonce : Route → Nat
  outbound : Nat → Option (Outbound n)
  consumed : Nat → Bool

def initial (ledger : Ledger.State n) : State n :=
  ⟨ledger, fun _ => 0, fun _ => 1, fun _ => none, fun _ => false⟩

def permitted (c : Registry n) (p : Controls n) (s : State n) (e : Call n) : Bool :=
  let k := c.key e.route
  p.registered e.route && p.enabled e.route && !p.paused (c.asset k) &&
  decide (0 < e.amount) &&
  match e.direction with
  | .send sender _ =>
    (s.outbound e.id).isNone && (c.homeDomain k != 0 || sender != c.vault k)
  | .receive caller _ =>
    caller == p.proofAuthority && !s.consumed e.id &&
    (c.homeDomain k != 0 || decide (e.amount ≤ s.locked k))

/-- When the vault itself is the recipient, release only retires the lock. -/
def operation (c : Registry n) (e : Call n) : Option (Ledger.Op n) :=
  let k := c.key e.route
  let asset := c.asset k
  let vault := c.vault k
  match e.direction with
  | .send sender _ =>
    if c.homeDomain k = 0 then some ⟨asset, .transfer sender vault e.amount⟩
    else some ⟨asset, .burn sender e.amount⟩
  | .receive _ recipient =>
    if c.homeDomain k = 0 then
      if recipient = vault then none else some ⟨asset, .transfer vault recipient e.amount⟩
    else some ⟨asset, .mint recipient e.amount⟩

def effect (auth : Ledger.Admit n) (l : Ledger.State n) : Option (Ledger.Op n) → Option (Ledger.State n)
  | none => some l
  | some op => Ledger.step auth l op

def record (c : Registry n) (s : State n) (e : Call n) (l : Ledger.State n) : State n :=
  let k := c.key e.route
  let locked := fun key =>
    if key = k ∧ c.homeDomain k = 0 then
      if e.outgoing then s.locked key + e.amount else s.locked key - e.amount
    else s.locked key
  match e.direction with
  | .send sender recipient =>
    let entry : Outbound n := ⟨e.route, sender, recipient, e.amount, s.nextNonce e.route⟩
    { s with
      ledger := l
      locked
      nextNonce := fun r => if r = e.route then s.nextNonce r + 1 else s.nextNonce r
      outbound := fun id => if id = e.id then some entry else s.outbound id }
  | .receive _ _ =>
    { s with ledger := l, locked, consumed := fun id => if id = e.id then true else s.consumed id }

def settle (c : Registry n) (p : Controls n) (auth : Ledger.Admit n)
    (s : State n) (e : Call n) : Option (State n) :=
  if permitted c p s e then
    (effect auth s.ledger (operation c e)).map (record c s e)
  else none

variable {c : Registry n} {p : Controls n} {auth : Ledger.Admit n}
  {s t u v : State n} {e f : Call n}

private theorem ok (h : settle c p auth s e = some t) :
    permitted c p s e ∧ effect auth s.ledger (operation c e) = some t.ledger ∧
    t = record c s e t.ledger := by
  unfold settle at h
  split at h
  · next guard =>
    obtain ⟨l, moved, rfl⟩ := Option.map_eq_some_iff.mp h
    have book : (record c s e l).ledger = l := by
      unfold record
      cases e.direction <;> rfl
    exact ⟨guard, by rw [book, moved], by rw [book]⟩
  · contradiction

theorem ledger_effect (h : settle c p auth s e = some t) :
    effect auth s.ledger (operation c e) = some t.ledger := (ok h).2.1

theorem route_guard (h : settle c p auth s e = some t) :
    p.registered e.route ∧ p.enabled e.route ∧
    p.paused (c.asset (c.key e.route)) = false ∧ 0 < e.amount := by
  have guard := (ok h).1
  simp [permitted] at guard
  exact ⟨guard.1.1.1.1, guard.1.1.1.2, guard.1.1.2, guard.1.2⟩

theorem outgoing_guard {sender : Fin n} {recipient : Nat}
    (h : settle c p auth s e = some t) (dir : e.direction = .send sender recipient) :
    s.outbound e.id = none ∧
    (c.homeDomain (c.key e.route) = 0 → sender ≠ c.vault (c.key e.route)) ∧
    t.outbound e.id = some ⟨e.route, sender, recipient, e.amount, s.nextNonce e.route⟩ ∧
    t.nextNonce e.route = s.nextNonce e.route + 1 := by
  obtain ⟨guard, _, recorded⟩ := ok h
  simp [permitted, dir] at guard
  rw [recorded]
  simp [record, dir, guard.2.1]
  exact fun home => guard.2.2.resolve_left (fun ne => ne home)

theorem incoming_guard {caller recipient : Fin n}
    (h : settle c p auth s e = some t) (dir : e.direction = .receive caller recipient) :
    caller = p.proofAuthority ∧ s.consumed e.id = false ∧ t.consumed e.id = true ∧
    (c.homeDomain (c.key e.route) = 0 → e.amount ≤ s.locked (c.key e.route)) := by
  obtain ⟨guard, _, recorded⟩ := ok h
  simp [permitted, dir] at guard
  exact ⟨guard.2.1.1, guard.2.1.2, by rw [recorded]; simp [record, dir],
    fun home => guard.2.2.resolve_left (fun ne => ne home)⟩

theorem preserves (h : settle c p auth s e = some t) (hs : Ledger.Backed s.ledger) :
    Ledger.Backed t.ledger := by
  have moved := (ok h).2.1
  cases op : operation c e with
  | none =>
    simp [op, effect] at moved
    rwa [← moved]
  | some instruction =>
    rw [op] at moved
    exact Ledger.preserves (o := instruction) moved hs

/-- All outbound calls debit the authenticated sender. Sora-home assets go
    to the bound vault and foreign-home assets reduce the local supply. -/
theorem outbound_exact {sender : Fin n} {recipient : Nat}
    (h : settle c p auth s e = some t) (dir : e.direction = .send sender recipient) :
    let k := c.key e.route
    let coin := c.asset k
    t.ledger.balance coin sender + e.amount = s.ledger.balance coin sender ∧
    if c.homeDomain k = 0 then
      t.ledger.balance coin (c.vault k) = s.ledger.balance coin (c.vault k) + e.amount ∧
      t.ledger.supply coin = s.ledger.supply coin
    else t.ledger.supply coin + e.amount = s.ledger.supply coin := by
  have moved := (ok h).2.1
  dsimp only
  split
  · next home =>
    have distinct := (outgoing_guard h dir).2.1 home
    simp [operation, dir, home, effect] at moved
    obtain ⟨_, balances, supply⟩ := Ledger.exact_step moved
    have loss := (balances sender).2
    have gain := (balances (c.vault (c.key e.route))).2
    simp [Ledger.credit, Ledger.debit, distinct, Ne.symm distinct] at loss gain
    exact ⟨loss, gain, by simpa [Ledger.issued, Ledger.destroyed] using supply⟩
  · next foreign =>
    simp [operation, dir, foreign, effect] at moved
    obtain ⟨_, balances, supply⟩ := Ledger.exact_step moved
    exact ⟨by simpa [Ledger.credit, Ledger.debit] using (balances sender).2,
      by simpa [Ledger.issued, Ledger.destroyed] using supply⟩

theorem inbound_exact {caller recipient : Fin n}
    (h : settle c p auth s e = some t) (dir : e.direction = .receive caller recipient) :
    let k := c.key e.route
    let coin := c.asset k
    if c.homeDomain k = 0 then
      if recipient = c.vault k then t.ledger = s.ledger
      else
        t.ledger.balance coin (c.vault k) + e.amount = s.ledger.balance coin (c.vault k) ∧
        t.ledger.balance coin recipient = s.ledger.balance coin recipient + e.amount ∧
        t.ledger.supply coin = s.ledger.supply coin
    else
      t.ledger.balance coin recipient = s.ledger.balance coin recipient + e.amount ∧
      t.ledger.supply coin = s.ledger.supply coin + e.amount := by
  have moved := (ok h).2.1
  dsimp only
  split
  · next home =>
    split
    · next self =>
      simpa [operation, dir, home, self, effect] using moved.symm
    · next distinct =>
      simp [operation, dir, home, distinct, effect] at moved
      obtain ⟨_, balances, supply⟩ := Ledger.exact_step moved
      have gain := (balances recipient).2
      have loss := (balances (c.vault (c.key e.route))).2
      simp [Ledger.credit, Ledger.debit, distinct, Ne.symm distinct] at loss gain
      exact ⟨loss, gain, by simpa [Ledger.issued, Ledger.destroyed] using supply⟩
  · next foreign =>
    simp [operation, dir, foreign, effect] at moved
    obtain ⟨_, balances, supply⟩ := Ledger.exact_step moved
    exact ⟨by simpa [Ledger.credit, Ledger.debit] using (balances recipient).2,
      by simpa [Ledger.issued, Ledger.destroyed] using supply⟩

/-- Locked totals are per key. An incoming release addressed to custody
    counts as a release even when there is no ledger transfer. -/
def localFlow (c : Registry n) (k : Key) (outgoing : Bool) (e : Call n) : Nat :=
  if k = c.key e.route ∧ c.homeDomain k = 0 ∧ e.outgoing = outgoing then e.amount else 0

/-- Supply changes count all foreign-home routes using the given ledger asset. -/
def foreignFlow (c : Registry n) (asset : Ledger.Asset) (outgoing : Bool) (e : Call n) : Nat :=
  let k := c.key e.route
  if asset = c.asset k ∧ c.homeDomain k ≠ 0 ∧ e.outgoing = outgoing then e.amount else 0

theorem locked_delta (h : settle c p auth s e = some t) (k : Key) :
    t.locked k + localFlow c k false e = s.locked k + localFlow c k true e := by
  rw [(ok h).2.2]
  by_cases key : k = c.key e.route
  · subst k
    cases dir : e.direction with
    | send sender recipient =>
      by_cases home : c.homeDomain (c.key e.route) = 0 <;>
        simp [record, dir, localFlow, Call.outgoing, home]
    | receive caller recipient =>
      by_cases home : c.homeDomain (c.key e.route) = 0
      · have cap := (incoming_guard h dir).2.2.2 home
        simp [record, dir, localFlow, Call.outgoing, home, Nat.sub_add_cancel cap]
      · simp [record, dir, localFlow, home]
  · cases dir : e.direction <;> simp [record, dir, key, localFlow]

theorem other_asset (h : settle c p auth s e = some t) {asset : Ledger.Asset}
    (other : asset ≠ c.asset (c.key e.route)) :
    t.ledger.supply asset = s.ledger.supply asset ∧
    t.ledger.balance asset = s.ledger.balance asset := by
  have moved := (ok h).2.1
  unfold operation at moved
  dsimp only at moved
  split at moved <;> split at moved
  · exact (Ledger.frame (by simpa [effect] using moved) asset other).2
  · exact (Ledger.frame (by simpa [effect] using moved) asset other).2
  · split at moved
    · simp [effect] at moved; simp [moved]
    · exact (Ledger.frame (by simpa [effect] using moved) asset other).2
  · exact (Ledger.frame (by simpa [effect] using moved) asset other).2

theorem supply_delta (h : settle c p auth s e = some t) (asset : Ledger.Asset) :
    t.ledger.supply asset + foreignFlow c asset true e =
      s.ledger.supply asset + foreignFlow c asset false e := by
  by_cases key : asset = c.asset (c.key e.route)
  · subst asset
    cases dir : e.direction with
    | send sender recipient =>
      have eq := (outbound_exact h dir).2
      by_cases home : c.homeDomain (c.key e.route) = 0
      · simp [home] at eq
        simpa [home, foreignFlow] using eq.2
      · simpa [home, foreignFlow, dir, Call.outgoing] using eq
    | receive caller recipient =>
      have eq := inbound_exact h dir
      by_cases home : c.homeDomain (c.key e.route) = 0
      · simp [home, foreignFlow]
        simp [home] at eq
        split at eq
        · rw [eq]
        · exact eq.2.2
      · simp [home] at eq
        simpa [home, foreignFlow, dir, Call.outgoing] using eq.2
  · simp [foreignFlow, key, (other_asset h key).1]

/-- Controls and host permissions may change between calls. -/
inductive Run (c : Registry n) : State n → List (Call n) → State n → Prop where
  | nil (s : State n) : Run c s [] s
  | cons {s t u : State n} {e : Call n} {calls : List (Call n)}
      {p : Controls n} {auth : Ledger.Admit n}
      (head : settle c p auth s e = some t) (tail : Run c t calls u) :
      Run c s (e :: calls) u

variable {calls : List (Call n)}

theorem conservation (h : Run c s calls t) (backed : Ledger.Backed s.ledger)
    (key : Key) (asset : Ledger.Asset) :
    Ledger.Backed t.ledger ∧
    t.locked key + (calls.map (localFlow c key false)).sum =
      s.locked key + (calls.map (localFlow c key true)).sum ∧
    t.ledger.supply asset + (calls.map (foreignFlow c asset true)).sum =
      s.ledger.supply asset + (calls.map (foreignFlow c asset false)).sum := by
  induction h with
  | nil => simp [backed]
  | cons head _ ih =>
    obtain ⟨last, locks, supply⟩ := ih (preserves head backed)
    have lockStep := locked_delta head key
    have supplyStep := supply_delta head asset
    refine ⟨last, ?_, ?_⟩ <;> simp only [List.map_cons, List.sum_cons] <;> omega

/-- Across *all* routes, releases for a key cannot exceed prior locks. -/
theorem release_limit {l : Ledger.State n} (h : Run c (initial l) calls t)
    (backed : Ledger.Backed l) (k : Key) :
    (calls.map (localFlow c k false)).sum ≤ (calls.map (localFlow c k true)).sum := by
  have eq := (conservation h backed k (c.asset k)).2.1
  simp [initial] at eq
  omega

private theorem monotone_step (h : settle c p auth s e = some t) (id : Nat) (route : Route) :
    (s.consumed id → t.consumed id) ∧
    (∀ r, s.outbound id = some r → t.outbound id = some r) ∧
    s.nextNonce route ≤ t.nextNonce route := by
  rw [(ok h).2.2]
  cases dir : e.direction with
  | send a recipient =>
    have fresh := (outgoing_guard h dir).1
    simp only [record, dir]
    refine ⟨fun used => used, ?_, ?_⟩
    · intro r found
      split
      · next same => simp [same, fresh] at found
      · exact found
    · split <;> omega
  | receive caller recipient =>
    simp [record, dir]
    intro used
    simp [used]

theorem monotone (h : Run c s calls t) (id : Nat) (route : Route) :
    (s.consumed id → t.consumed id) ∧
    (∀ r, s.outbound id = some r → t.outbound id = some r) ∧
    s.nextNonce route ≤ t.nextNonce route := by
  induction h with
  | nil => simp
  | cons head _ ih =>
    obtain ⟨used, saved, le⟩ := monotone_step head id route
    exact ⟨ih.1 ∘ used, fun r => ih.2.1 r ∘ saved r, Nat.le_trans le ih.2.2⟩

/-- A previously settled message cannot be finalized again, including through
    a different route, proof authority, amount or recipient. -/
theorem no_repeat_inbound {caller recipient other dst : Fin n}
    (first : settle c p auth s e = some t) (dir : e.direction = .receive caller recipient)
    (later : Run c t calls u) (second : f.direction = .receive other dst) (same : f.id = e.id)
    (controls : Controls n) (admit : Ledger.Admit n) :
    settle c controls admit u f = none := by
  have used := (monotone later e.id e.route).1 (incoming_guard first dir).2.2.1
  simp [settle, permitted, second, same, used]

theorem outbound_unique {sender other : Fin n} {recipient dst : Nat}
    (first : settle c p auth s e = some t) (dir : e.direction = .send sender recipient)
    (later : Run c t calls u) (second : f.direction = .send other dst)
    (controls : Controls n) (admit : Ledger.Admit n) :
    (f.id = e.id → settle c controls admit u f = none) ∧
    (f.route = e.route → s.nextNonce e.route < u.nextNonce f.route) := by
  obtain ⟨_, _, recorded, incremented⟩ := outgoing_guard first dir
  have saved := (monotone later e.id e.route).2.1 _ recorded
  have le := (monotone later e.id e.route).2.2
  constructor
  · intro same
    simp [settle, permitted, second, same, saved]
  · intro same
    rw [same]
    omega

/-- For custody solvency, isolate the local asset from unrelated keys.
    The registry itself permits aliases. The preceding accounting, nonce
    and replay results do not require this extra separation hypothesis. -/
theorem custody_backed (h : Run c s calls t) (k : Key) (home : c.homeDomain k = 0)
    (isolated : ∀ j, c.asset j = c.asset k → j = k)
    (enough : s.locked k ≤ s.ledger.balance (c.asset k) (c.vault k)) :
    t.locked k ≤ t.ledger.balance (c.asset k) (c.vault k) := by
  induction h with
  | nil => exact enough
  | @cons s t u e calls p auth head _ ih =>
    apply ih
    have delta := locked_delta head k
    by_cases key : c.key e.route = k
    · cases dir : e.direction with
      | send sender recipient =>
        have eq := (outbound_exact head dir).2
        simp [key, home] at eq
        simp [localFlow, key, home, dir, Call.outgoing] at delta
        omega
      | receive caller recipient =>
        have eq := inbound_exact head dir
        simp [key, home] at eq
        simp [localFlow, key, home, dir, Call.outgoing] at delta
        split at eq
        · rw [eq]; omega
        · omega
    · have diff : c.asset k ≠ c.asset (c.key e.route) := fun eq => key (isolated _ eq.symm)
      rw [(other_asset head diff).2]
      simp [localFlow, Ne.symm key] at delta
      exact delta ▸ enough

end SoraSwap.Settlement
