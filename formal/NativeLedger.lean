import Lean
import Iroha.Isi.Asset.NumericTransfer
import Iroha.Isi.Asset.NumericBurn
import Iroha.Isi.Asset.NumericMint
import Iroha.Isi.Registry.LifecycleDefinition

/-!
Check against the Iroha checkout's own pinned Lean project. These are handler
models, including their admission and settlement effects. A batch chains the
actual shared ledgers of successful runs. Family state is local to each handler,
so this overapproximates the allowed traces. No compiler, Rust or ABI refinement
is inferred from this proof.
-/
namespace SoraSwap.Native
open Iroha Iroha.Isi.Asset.Numeric
open Iroha.Isi.Registry.LifecycleDefinition (Input ordinary direct)

def debit (l : Ledger) (k : AssetKey) : LedgerEvent → Nat
  | .move s _ q | .burn s q => if k = s then q else 0
  | .relocate s _ => if k = s then l.amount s else 0
  | _ => 0

def credit (l : Ledger) (k : AssetKey) : LedgerEvent → Nat
  | .move _ t q | .mint t q => if k = t then q else 0
  | .relocate s t => if k = t then l.amount s else 0
  | _ => 0

/-- Relocations carry the actual pre-event balance, even after earlier moves. -/
def total (f : Ledger → AssetKey → LedgerEvent → Nat) (k : AssetKey) :
    Ledger → List LedgerEvent → Nat
  | _, [] => 0
  | l, e :: es =>
    match e.apply l with
    | .error _ => 0
    | .ok m => f l k e + total f k m es

theorem exact_event {l v : Ledger} {e : LedgerEvent} (k : AssetKey)
    (ok : e.apply l = .ok v) (keep : e.retires k.definition = false) :
    debit l k e ≤ l.amount k ∧
    v.amount k + debit l k e = l.amount k + credit l k e := by
  cases e with
  | move s t q =>
    obtain ⟨_, funded, _, _, _, _, _, _, amount⟩ := Ledger.move_ok ok
    rw [amount k]
    simp only [debit, credit]
    by_cases same : s = t
    · subst t; by_cases h : k = s <;> simp [h, funded]
    by_cases hs : k = s
    · simp [hs, same, funded, Nat.sub_add_cancel funded]
    by_cases ht : k = t <;> simp [hs, ht, same, Ne.symm same]
  | mint t q =>
    obtain ⟨_, _, _, _, _, amount⟩ := Ledger.mint_ok ok
    rw [amount k]
    by_cases h : k = t <;> simp [debit, credit, h]
  | burn s q =>
    obtain ⟨funded, _, _, _, _, _, _, amount⟩ := Ledger.burn_ok ok
    rw [amount k]
    by_cases h : k = s <;> simp [debit, credit, h, funded, Nat.sub_add_cancel funded]
  | relocate s t =>
    obtain ⟨_, distinct, empty, _, _, _, amount⟩ := Ledger.relocate_ok ok
    have zero : l.amount t = 0 := by simp [Ledger.amount, empty]
    rw [amount k]
    by_cases hs : k = s
    · simp [hs, distinct, debit, credit]
    by_cases ht : k = t <;> simp [hs, ht, debit, credit, Ne.symm distinct, zero]
  | account => simp [LedgerEvent.apply] at ok; subst v; simp [debit, credit, Ledger.amount]
  | define =>
    simp only [LedgerEvent.apply] at ok
    split at ok
    · contradiction
    · cases ok; simp [debit, credit, Ledger.amount]
  | retire d =>
    have ne : k.definition ≠ d := by simpa [LedgerEvent.retires] using keep
    simp only [LedgerEvent.apply] at ok
    split at ok
    · contradiction
    · cases ok; simp [debit, credit, Ledger.amount, ne]

theorem exact_trace {l v : Ledger} {es : List LedgerEvent} (k : AssetKey)
    (ok : replay es l = .ok v) (keep : ∀ e ∈ es, e.retires k.definition = false) :
    v.amount k + total debit k l es = l.amount k + total credit k l es := by
  induction es generalizing l with
  | nil => simp [replay] at ok; simp [ok, total]
  | cons e es ih =>
    obtain ⟨m, step, rest⟩ := replay_cons_ok ok
    have delta := (exact_event k step (keep e List.mem_cons_self)).2
    have later := ih rest (fun a h => keep a (List.mem_cons_of_mem e h))
    simp only [total, step]
    omega

inductive Handler : {σ : Type} → Prog σ Unit → Prop
  | send (a s t q) : Handler (Transfer.exec a s t q)
  | mint (a k q) : Handler (Mint.exec a k q)
  | burn (a k q) : Handler (Burn.exec a k q)
  | register (a i) : Handler (ordinary a i)
  | registerSpace (a i id) : Handler (direct a i id)

private theorem keeps {σ : Type} {p : Prog σ Unit} (handler : Handler p) (w : World σ)
    (d : AssetDefId) : ∀ e ∈ p.trace w, e.retires d = false := by
  suffices ∃ c : Effects, p.Within c ∧ c.retires = false by
    obtain ⟨c, within, disabled⟩ := this
    intro e he
    have allowed := within.trace_allows w e he
    cases e <;> simp_all [LedgerEvent.retires, Effects.allows]
  cases handler with
  | send => exact ⟨transferClass, Transfer.within _ _ _ _, rfl⟩
  | mint => exact ⟨mintClass, Mint.within _ _ _, rfl⟩
  | burn => exact ⟨burnClass, Burn.within _ _ _, rfl⟩
  | register => exact ⟨Iroha.Isi.Registry.LifecycleDefinition.effect,
      Iroha.Isi.Registry.LifecycleDefinition.ordinary_within _ _, rfl⟩
  | registerSpace => exact ⟨Iroha.Isi.Registry.LifecycleDefinition.effect,
      Iroha.Isi.Registry.LifecycleDefinition.direct_within _ _ _, rfl⟩

inductive Batch : Ledger → List LedgerEvent → Ledger → Prop
  | empty (l) : Batch l [] l
  | cons {σ : Type} {p : Prog σ Unit} {w u : World σ} {es v}
      (handler : Handler p) (ok : p.run w = .ok ((), u)) (tail : Batch u.ledger es v) :
      Batch w.ledger (p.trace w ++ es) v

theorem Batch.replayed {l v : Ledger} {es : List LedgerEvent} (h : Batch l es v) :
    replay es l = .ok v ∧ ∀ a, ∀ e ∈ es, e.retires a = false := by
  induction h with
  | empty => simp [replay]
  | @cons σ p w u es v handler ok tail ih =>
    refine ⟨by rw [replay_append, run_replay ok]; exact ih.1, ?_⟩
    intro a e he
    exact (List.mem_append.mp he).elim (keeps handler w a e) (ih.2 a e)

/-- Amounts under an unregistered definition must be zero. For registered
definitions this checks the actual numeric scale, including the unbounded
scale case. It is independent of the set of touched accounts. -/
def Precise (spec : Option NumericSpec) (q : Nat) : Prop :=
  match spec with
  | none => q = 0
  | some s => s.admits q = true

structure Scaled (l : Ledger) : Prop where
  balance : ∀ k, Precise (l.spec k.definition) (l.amount k)
  supply : ∀ d, Precise (l.spec d) (l.supply d)

private theorem precise_zero (s : Option NumericSpec) : Precise s 0 := by
  cases s <;> simp [Precise]

private theorem precise_add {s : NumericSpec} {spec : Option NumericSpec} {a q : Nat}
    (base : Precise spec a) (present : spec = some s) (allowed : s.admits q = true) :
    Precise spec (a + q) := by
  subst spec
  exact NumericSpec.admits_add base allowed

private theorem precise_sub {s : NumericSpec} {spec : Option NumericSpec} {a q : Nat}
    (base : Precise spec a) (present : spec = some s) (allowed : s.admits q = true) :
    Precise spec (a - q) := by
  subst spec
  exact NumericSpec.admits_sub base allowed

private theorem new_definition {spec : Option NumericSpec} {s : NumericSpec} {q : Nat}
    (old : Precise spec q) (missing : spec.isSome = false) : Precise (some s) q := by
  cases spec with
  | none =>
    change q = 0 at old
    exact old.symm ▸ precise_zero _
  | some => contradiction

private theorem scaled_event {l m : Ledger} {e : LedgerEvent} (v : Scaled l)
    (ok : e.apply l = .ok m) : Scaled m := by
  cases e with
  | move src dst q =>
    obtain ⟨same, _, _, _, ⟨s, present, amount⟩, supply, spec, _, change⟩ := Ledger.move_ok ok
    constructor
    · intro k
      rw [change, spec]
      split
      · exact v.balance k
      split
      · subst k
        exact precise_sub (v.balance src) present amount
      split
      · subst k
        rw [same] at present
        exact precise_add (v.balance dst) present amount
      exact v.balance k
    · rw [spec, supply]
      exact v.supply
  | mint dst q =>
    obtain ⟨_, ⟨s, present, amount⟩, spec, _, supply, balance⟩ := Ledger.mint_ok ok
    constructor
    · intro k
      rw [spec, balance]
      split
      · subst k
        exact precise_add (v.balance dst) present amount
      exact v.balance k
    · intro d
      rw [spec, supply]
      split
      · subst d
        exact precise_add (v.supply _) present amount
      exact v.supply d
  | burn src q =>
    obtain ⟨_, _, _, ⟨s, present, amount⟩, spec, _, supply, balance⟩ := Ledger.burn_ok ok
    constructor
    · intro k
      rw [spec, balance]
      split
      · subst k
        exact precise_sub (v.balance src) present amount
      exact v.balance k
    · intro d
      rw [spec, supply]
      split
      · subst d
        exact precise_sub (v.supply _) present amount
      exact v.supply d
  | relocate src dst =>
    obtain ⟨same, _, _, supply, spec, _, change⟩ := Ledger.relocate_ok ok
    constructor
    · intro k
      rw [spec, change]
      split
      · exact precise_zero _
      split
      · subst k
        rw [← same]
        exact v.balance src
      exact v.balance k
    · rw [spec, supply]
      exact v.supply
  | account =>
    simp [LedgerEvent.apply] at ok
    subst m
    exact ⟨v.balance, v.supply⟩
  | define d s =>
    simp only [LedgerEvent.apply] at ok
    split at ok
    · contradiction
    next absent =>
      cases ok
      have missing : (l.spec d).isSome = false := by simpa using absent
      constructor
      · intro k
        change Precise (if k.definition = d then some s else l.spec k.definition) (l.amount k)
        split
        · next eq => exact new_definition (v.balance k) (by rw [eq, missing])
        · exact v.balance k
      · intro key
        dsimp only
        split
        · subst key
          exact new_definition (v.supply d) missing
        · exact v.supply key
  | retire d =>
    simp only [LedgerEvent.apply] at ok
    split at ok
    · contradiction
    cases ok
    constructor
    · intro k
      by_cases eq : k.definition = d
      · simp [Ledger.amount, eq, Precise]
      · simpa [Ledger.amount, eq] using v.balance k
    · intro key
      by_cases eq : key = d
      · simp [eq, Precise]
      · simpa [eq] using v.supply key

/-- Every intermediate state of a successful native batch respects the
definition scale at every balance key and total. Includes fee and registry
events in the handlers' traces. -/
theorem precision_at_prefix {l v : Ledger} {es before after : List LedgerEvent}
    (ok : Batch l es v) (entry : Scaled l) (cut : es = before ++ after) :
    ∃ m, replay before l = .ok m ∧ Scaled m ∧ replay after m = .ok v := by
  have prefix_ok {start stop : Ledger} {events : List LedgerEvent} (initial : Scaled start)
      (ran : replay events start = .ok stop) : Scaled stop := by
    induction events generalizing start with
    | nil => simp [replay] at ran; exact ran ▸ initial
    | cons e es ih =>
      obtain ⟨_, first, rest⟩ := replay_cons_ok ran
      exact ih (scaled_event initial first) rest
  have full := ok.replayed.1
  rw [cut, replay_append] at full
  cases reached : replay before l with
  | error _ => simp [reached] at full
  | ok m => exact ⟨m, rfl, prefix_ok entry reached, by simpa [reached] using full⟩

/-- Once an asset is registered, these operations cannot replace its numeric
    specification, even by registering the same symbol again. -/
theorem specification_fixed {l v : Ledger} {es : List LedgerEvent}
    (h : Batch l es v) {d spec} (present : l.spec d = some spec) :
    v.spec d = some spec := by
  obtain ⟨ok, keep⟩ := h.replayed
  clear h
  induction es generalizing l with
  | nil => simp [replay] at ok; exact ok ▸ present
  | cons e es ih =>
    obtain ⟨m, step, rest⟩ := replay_cons_ok ok
    have stays := keep d e List.mem_cons_self
    apply ih _ rest (fun a x hx => keep a x (List.mem_cons_of_mem _ hx))
    cases e with
    | move =>
      obtain ⟨_, _, _, _, _, _, frame, _⟩ := Ledger.move_ok step
      rw [frame, present]
    | mint =>
      obtain ⟨_, _, frame, _⟩ := Ledger.mint_ok step
      rw [frame, present]
    | burn =>
      obtain ⟨_, _, _, _, frame, _⟩ := Ledger.burn_ok step
      rw [frame, present]
    | relocate =>
      obtain ⟨_, _, _, _, frame, _⟩ := Ledger.relocate_ok step
      rw [frame, present]
    | account => simp [LedgerEvent.apply] at step; subst m; exact present
    | define other s =>
      simp only [LedgerEvent.apply] at step
      split at step
      · contradiction
      · next absent =>
        cases step
        have ne : d ≠ other := by intro eq; subst other; simp [present] at absent
        simp [ne, present]
    | retire other =>
      have ne : d ≠ other := by simpa [LedgerEvent.retires] using stays
      simp only [LedgerEvent.apply] at step
      split at step
      · contradiction
      · cases step; simp [ne, present]

/-- A subsequent registration cannot replace the definition, even when
    switching between ordinary registration and a direct data space. -/
def Installed (v : Ledger) (i : Input) : Prop :=
  v.spec i.id = some i.spec ∧
  ∀ b (j : Input) (x y : World Iroha.Isi.Registry.LifecycleDefinition.State),
    j.id = i.id → x.ledger = v →
    (ordinary b j).run x ≠ .ok ((), y) ∧ ∀ id, (direct b j id).run x ≠ .ok ((), y)

private theorem installed {l es v} {i : Input} (later : Batch l es v)
    (present : l.spec i.id = some i.spec) : Installed v i := by
  have same := specification_fixed later present
  refine ⟨same, ?_⟩
  intro b j x y key start
  constructor
  · intro accepted
    have fresh := (Iroha.Isi.Registry.LifecycleDefinition.ordinary_installs accepted).1
    rw [key, start, same] at fresh
    contradiction
  · intro id accepted
    have fresh := (Iroha.Isi.Registry.LifecycleDefinition.direct_installs accepted).1
    rw [key, start, same] at fresh
    contradiction

theorem registered_once {a i w u} (ok : (ordinary a i).run w = .ok ((),u))
    (live : w.fam.geometry.context.genesis = false)
    {es v} (later : Batch u.ledger es v) :
    i.domain.bind w.fam.domains = some a ∧ w.ledger.spec i.id = none ∧
    u.ledger.bal = w.ledger.bal ∧ u.ledger.supply = w.ledger.supply ∧ Installed v i := by
  have authority := Iroha.Isi.Registry.LifecycleDefinition.ordinary_authority ok
  obtain ⟨absent, present⟩ := Iroha.Isi.Registry.LifecycleDefinition.ordinary_installs ok
  obtain ⟨bal, supply⟩ := Iroha.Isi.Registry.LifecycleDefinition.ordinary_conserves ok
  exact ⟨by simpa [live] using authority, absent, bal, supply, installed later present⟩

theorem space_registered_once {a i id w u} (ok : (direct a i id).run w = .ok ((),u))
    {es v} (later : Batch u.ledger es v) :
    Iroha.Isi.Registry.LifecycleNamespace.owner w.fam.dir id = .ok (some a) ∧
    w.fam.geometry.txRoute = some id ∧ w.fam.geometry.worldRoute = some id ∧
    w.ledger.spec i.id = none ∧
    u.fam.homes i.id = some (Iroha.Isi.Registry.LifecycleDefinition.incarnation w.fam i, id) ∧
    u.ledger.bal = w.ledger.bal ∧ u.ledger.supply = w.ledger.supply ∧ Installed v i := by
  obtain ⟨owner, tx, world⟩ := Iroha.Isi.Registry.LifecycleDefinition.direct_authority ok
  obtain ⟨absent, present, home⟩ := Iroha.Isi.Registry.LifecycleDefinition.direct_installs ok
  obtain ⟨bal, supply⟩ := Iroha.Isi.Registry.LifecycleDefinition.direct_conserves ok
  exact ⟨owner, tx, world, absent, home, bal, supply, installed later present⟩

theorem native_accounting {l v : Ledger} {es : List LedgerEvent}
    (h : Batch l es v) (k : AssetKey) (d : AssetDefId) :
    v.amount k + total debit k l es = l.amount k + total credit k l es ∧
    v.supply d + burnedBy d es = l.supply d + mintedBy d es ∧
    (∀ ks : List AssetKey, ks.Nodup → (∀ key ∈ touchedKeys es, key ∈ ks) →
      l.Backed ks → v.Backed ks) := by
  have replayed := h.replayed
  exact ⟨exact_trace k replayed.1 (replayed.2 _),
    replay_supply replayed.1 d (replayed.2 d), fun _ => replay_backed replayed.1⟩

/-- Group the scopes a user controls for one definition. Choose each key
    once. No global enumeration of principals or scopes is necessary. -/
def holdings (keys : List AssetKey) (l : Ledger) := (keys.map l.amount).sum

private def postings (f : Ledger → AssetKey → LedgerEvent → Nat)
    (keys : List AssetKey) (l : Ledger) (e : LedgerEvent) :=
  (keys.map (fun k => f l k e)).sum

/-- Cancel internal movements within each event, never across events.
    A later refund therefore cannot hide an earlier outgoing payment. -/
def outgoing (keys : List AssetKey) (l : Ledger) (e : LedgerEvent) :=
  postings debit keys l e - postings credit keys l e

def incoming (keys : List AssetKey) (l : Ledger) (e : LedgerEvent) :=
  postings credit keys l e - postings debit keys l e

private theorem at_key (keys : List AssetKey) (unique : keys.Nodup) (s : AssetKey) (q : Nat) :
    (keys.map fun k => if k = s then q else 0).sum = if s ∈ keys then q else 0 := by
  induction keys with
  | nil => simp
  | cons k keys ih =>
    obtain ⟨absent, rest⟩ := List.nodup_cons.mp unique
    by_cases same : k = s
    · subst k; simp [ih rest, absent]
    · simp [same, Ne.symm same, ih rest]

theorem outgoing_principal (keys : List AssetKey) (unique : keys.Nodup)
    (l : Ledger) (s t : AssetKey) (q : Nat) :
    outgoing keys l (.move s t q) = (if s ∈ keys ∧ t ∉ keys then q else 0) ∧
    outgoing keys l (.relocate s t) = (if s ∈ keys ∧ t ∉ keys then l.amount s else 0) ∧
    outgoing keys l (.burn s q) = (if s ∈ keys then q else 0) ∧
    outgoing keys l (.mint t q) = 0 := by
  have zeros : (keys.map fun _ => (0 : Nat)).sum = 0 := by
    clear unique
    induction keys <;> simp_all
  simp only [outgoing, postings, debit, credit, at_key keys unique, zeros]
  by_cases src : s ∈ keys <;> by_cases dst : t ∈ keys <;> simp [src, dst]

def across (f : List AssetKey → Ledger → LedgerEvent → Nat) (keys : List AssetKey) :
    Ledger → List LedgerEvent → Nat
  | _, [] => 0
  | l, e :: es =>
    match e.apply l with
    | .error _ => 0
    | .ok m => f keys l e + across f keys m es

private theorem group_delta {l v : Ledger} {e : LedgerEvent} (keys : List AssetKey)
    (balance : ∀ k, v.amount k + debit l k e = l.amount k + credit l k e) :
    holdings keys v + outgoing keys l e = holdings keys l + incoming keys l e := by
  have raw : holdings keys v + postings debit keys l e =
      holdings keys l + postings credit keys l e := by
    induction keys with
    | nil => rfl
    | cons k rest ih =>
      have h := balance k
      simp only [holdings, postings, List.map_cons, List.sum_cons] at ih ⊢
      omega
  unfold outgoing incoming
  omega

private theorem group_event {l v : Ledger} {e : LedgerEvent} (keys : List AssetKey)
    (ok : e.apply l = .ok v) (keep : ∀ d, e.retires d = false) :
    holdings keys v + outgoing keys l e = holdings keys l + incoming keys l e :=
  group_delta keys (fun k => (exact_event k ok (keep _)).2)

/-- All native fees, transfers and burns leaving the group count against
    the same limit. The second result applies to any independent cap on
    those charges, including zero. It does not assume a cap is enforced. -/
theorem group_accounting {l v : Ledger} {es : List LedgerEvent} (h : Batch l es v)
    (keys : List AssetKey) :
    holdings keys v + across outgoing keys l es =
      holdings keys l + across incoming keys l es ∧
    ∀ limit, across outgoing keys l es ≤ limit → holdings keys l ≤ holdings keys v + limit := by
  obtain ⟨ok, keep⟩ := h.replayed
  clear h
  suffices eq : holdings keys v + across outgoing keys l es =
      holdings keys l + across incoming keys l es from ⟨eq, by intro limit le; omega⟩
  induction es generalizing l with
  | nil => simp [replay] at ok; simp [ok, across]
  | cons e es ih =>
    obtain ⟨m, step, rest⟩ := replay_cons_ok ok
    have start := group_event keys step (fun d => keep d e List.mem_cons_self)
    have later := ih rest (fun d a ha => keep d a (List.mem_cons_of_mem e ha))
    simp only [across, step]
    omega

/-- A decrease has an actual outgoing event in the successful trace.
    The prefix identifies the ledger used to value a relocation. -/
theorem loss_witness {l v : Ledger} {es : List LedgerEvent} (h : Batch l es v)
    (keys : List AssetKey) (unique : keys.Nodup) (loss : holdings keys v < holdings keys l) :
    ∃ before e after m, es = before ++ e :: after ∧ replay before l = .ok m ∧
      match e with
      | .move s t q => s ∈ keys ∧ t ∉ keys ∧ 0 < q
      | .relocate s t => s ∈ keys ∧ t ∉ keys ∧ 0 < m.amount s
      | .burn s q => s ∈ keys ∧ 0 < q
      | _ => False := by
  have pos : 0 < across outgoing keys l es := by
    have bound := (group_accounting h keys).1
    omega
  clear h loss
  induction es generalizing l with
  | nil => simp [across] at pos
  | cons e es ih =>
    cases step : e.apply l with
    | error => simp [across, step] at pos
    | ok u =>
      simp only [across, step] at pos
      by_cases charged : 0 < outgoing keys l e
      · refine ⟨[], e, es, l, rfl, rfl, ?_⟩
        cases e with
        | move s t q =>
          rw [(outgoing_principal keys unique l s t q).1] at charged
          split at charged
          · rename_i crossing
            exact ⟨crossing.1, crossing.2, charged⟩
          · contradiction
        | relocate s t =>
          rw [(outgoing_principal keys unique l s t 0).2.1] at charged
          split at charged
          · rename_i crossing
            exact ⟨crossing.1, crossing.2, charged⟩
          · contradiction
        | burn s q =>
          rw [(outgoing_principal keys unique l s s q).2.2.1] at charged
          split at charged
          · exact ⟨by assumption, charged⟩
          · contradiction
        | mint t q => simp [(outgoing_principal keys unique l t t q).2.2.2] at charged
        | account | define | retire => simp [outgoing, postings, debit, credit] at charged
      · obtain ⟨xs, a, ys, m, eq, prefixOk, proof⟩ := ih (l := u) (by omega)
        exact ⟨e :: xs, a, ys, m, by simp [eq], by simpa [replay, step] using prefixOk, proof⟩

/-- A source scope is resolved, but resolution cannot substitute a different
    account or definition. The exact-key permission includes the resolved scope. -/
theorem transfer_authorized {a s t q w v}
    (h : (Transfer.exec a s t q).run w = .ok ((),v)) :
    q ≠ 0 ∧ ∃ k, Iroha.Isi.Asset.Routing.resolve w.fam.routing w.ledger s = .ok k ∧
      k.account = s.account ∧ k.definition = s.definition ∧
      (a = s.account ∨
        (w.ledger.account a = true ∧
          (⟨"CanTransferAsset", tokenKey k⟩ ∈ w.authz.direct a ∨
           ⟨"CanTransferAssetWithDefinition", [s.definition.id]⟩ ∈ w.authz.direct a)) ∨
        ∃ r ∈ w.authz.roles a, ∃ ps, w.authz.rolePerms r = some ps ∧
          (⟨"CanTransferAsset", tokenKey k⟩ ∈ ps ∨
           ⟨"CanTransferAssetWithDefinition", [s.definition.id]⟩ ∈ ps)) := by
  obtain ⟨k, resolved, auth⟩ := Transfer.authority _ _ _ _ _ _ h
  obtain ⟨owner, asset⟩ := Iroha.Isi.Asset.Routing.resolve_preserves_identity resolved
  refine ⟨Transfer.positive h, k, resolved, owner, asset, ?_⟩
  simp [sourceAuthority, owner, asset, Option.any, or_assoc] at auth
  rcases auth with h | h | ⟨r, member, grant⟩
  · exact .inl h
  · exact .inr (.inl h)
  · cases role : w.authz.rolePerms r with
    | none => simp [role] at grant
    | some ps =>
      exact .inr (.inr ⟨r, member, ps, role, by simpa [role] using grant⟩)

/-- Neither issue nor destruction is allowed solely by knowing an asset ID. -/
theorem mint_authorized {a k q w v}
    (h : (Mint.exec a k q).run w = .ok ((),v))
    (live : w.fam.maintenance.controls.genesis = false)
    (other : w.fam.maintenance.controls.owner k.definition ≠ some a) :
    q ≠ 0 ∧ w.ledger.account a = true ∧
      (w.authz.holds a ⟨"CanMintAssetWithDefinition", [k.definition.id]⟩ = true ∨
       w.authz.holds a ⟨"CanMintAssetToAccount", [k.definition.id, k.account.id]⟩ = true) := by
  refine ⟨Mint.positive _ _ _ _ _ h, ?_⟩
  simpa [supplyAuthority, live, other] using Mint.authority _ _ _ _ _ h

theorem burn_authorized {a k q w v}
    (h : (Burn.exec a k q).run w = .ok ((),v))
    (live : w.fam.maintenance.controls.genesis = false)
    (other : w.fam.maintenance.controls.owner k.definition ≠ some a)
    (third : k.account ≠ a) :
    w.ledger.account a = true ∧
      (w.authz.holds a ⟨"CanBurnAsset", tokenKey k⟩ = true ∨
       w.authz.holds a ⟨"CanBurnAssetWithDefinition", [k.definition.id]⟩ = true) := by
  simpa [supplyAuthority, live, other, third] using Burn.authority _ _ _ _ _ h


private theorem bind_accepted {α β : Type} (x : Except Err α) (f : α → Except Err β) (b : β) :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [Bind.bind, Except.bind]

open Iroha.Isi.Asset

/-- An explicitly scoped request cannot be redirected to another
    data space by either a hint or an independently selected world route. -/
theorem explicit_scope {routing ledger k hint r}
    (resolved : Routing.resolve routing ledger k hint = .ok r)
    (explicit : k.scope ≠ .global) : r = k := by
  rcases k with ⟨account, definition, _ | ds⟩
  · contradiction
  unfold Routing.resolve at resolved
  simp only [bind, Except.bind, pure, Except.pure, check, lookup] at resolved
  repeat' first | split at resolved | contradiction | cases resolved; simp_all

namespace AdmissionFrame

/-- Lifting maintenance to the numeric state changes only its own family field. -/
theorem settle_routing {k w v} (h : (settle k).run w = .ok ((),v)) :
    v.fam.routing = w.fam.routing := by
  rw [settle, Prog.run_lift] at h
  split at h <;> cases h
  rfl

theorem observe_routing {k w v} (h : (observe k).run w = .ok ((),v)) :
    v.fam.routing = w.fam.routing := by
  unfold observe at h
  obtain ⟨_,hs,rfl⟩ := mutate_ok.mp h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hs
  repeat' split at hs
  all_goals cases hs <;> rfl

private theorem control_routing {k r w v} (h : (updateControl k r).run w = .ok ((),v)) :
    v.fam.routing = w.fam.routing := by
  unfold updateControl at h
  obtain ⟨_,m,hm,hc⟩ := bind_ok_iff.mp h
  obtain ⟨_,hs,rfl⟩ := mutate_ok.mp hc
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hs
  split at hs <;> cases hs
  exact settle_routing (v := m) hm

private theorem principal_routing {p w v} (h : (principal p).run w = .ok ((),v)) :
    v.fam.routing = w.fam.routing := by
  unfold principal at h
  simp only [bind_ok_iff, view_ok_iff, readResult_ok, require_ok_iff, move_ok_iff,
    modifyFam_ok_iff] at h
  obtain ⟨_,_,⟨_,rfl⟩,_,_,⟨_,rfl⟩,_,_,⟨_,rfl⟩,_,_,⟨_,_,rfl⟩,_,_,rfl,_,m,hs,hd⟩ := h
  have hx := observe_routing hs
  have frame (l p rows s) : (applyIndices l p rows s).routing = s.routing := by
    unfold applyIndices
    split <;> rfl
  simp only [frame] at hx
  split at hd
  · exact (observe_routing hd).trans hx
  · rw [(pure_ok_iff.mp hd).2]
    exact hx

private theorem retail_routing {u w v} (h : (putRetail u).run w = .ok ((),v)) :
    v.fam.routing = w.fam.routing := by
  unfold putRetail at h
  obtain ⟨_,hs,rfl⟩ := mutate_ok.mp h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hs
  split at hs <;> cases hs
  rfl

private theorem persist_routing {p w v} (h : (persistPlan p).run w = .ok ((),v)) :
    v.fam.routing = w.fam.routing := by
  unfold persistPlan at h
  cases hc : p.controlAfter <;> cases hr : p.retail <;>
    simp only [hc, hr, bind_ok_iff, pure_ok_iff] at h
  · obtain ⟨_,_,⟨_,rfl⟩,_,rfl⟩ := h
    rfl
  · obtain ⟨_,_,⟨_,rfl⟩,hu⟩ := h
    exact retail_routing hu
  · obtain ⟨_,_,hu,_,rfl⟩ := h
    exact control_routing hu
  · obtain ⟨_,_,hu,ht⟩ := h
    exact (retail_routing ht).trans (control_routing hu)

theorem apply_routing {p w v} (h : (applyPlan p false).run w = .ok ((),v)) :
    v.fam.routing = w.fam.routing := by
  obtain ⟨r,n,x,m,hr,hs,hd,hp,hc⟩ := applyPlan_window h
  have record : r.fam.routing = w.fam.routing := by
    unfold Recorded at hr
    split at hr
    · unfold recordPayment at hr
      obtain ⟨_,hrec,rfl⟩ := mutate_ok.mp hr
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hrec
      split at hrec <;> cases hrec
      rfl
    · rw [(pure_ok_iff.mp hr).2]
  rw [persist_routing hc, principal_routing hp, settle_routing hd, settle_routing hs, record]

private theorem transfer_routing {a d s t q w v} (h : (feeTransfer a d s t q).run w = .ok ((),v)) :
    v.fam.routing = w.fam.routing := by
  unfold feeTransfer at h
  simp only [bind_ok_iff, read_ok, view_ok_iff, prepare_ok, wrap, Transcript.wrap_ok] at h
  obtain ⟨_,_,⟨_,rfl⟩,_,_,⟨_,rfl⟩,p,m,prep,_,_,⟨_,rfl⟩,hw⟩ := h
  obtain ⟨_,_,_,_,_,recv,_,hs,hd,_⟩ := prep
  obtain ⟨_,rfl⟩ := read_ok.mp recv
  obtain ⟨_,_,_,_,_,_,ha,rfl⟩ := hw
  exact (apply_routing ha).trans ((settle_routing hd).trans (settle_routing hs))

private theorem burn_routing {a s q w v} (h : (feeBurn a s q).run w = .ok ((),v)) :
    v.fam.routing = w.fam.routing := by
  unfold feeBurn at h
  simp only [bind_ok_iff, read_ok] at h
  obtain ⟨_,_,⟨_,rfl⟩,_,_,hk,_,_,⟨_,rfl⟩,_,_,debitOk,hc⟩ := h
  obtain ⟨_,_,_,_,_,hm,_,_,ho⟩ := (debit_ok ..).mp debitOk
  have hx := (observe_routing ho).trans ((settle_routing hm).trans (settle_routing hk))
  split at hc
  · exact (control_routing hc).trans hx
  · rw [(pure_ok_iff.mp hc).2]
    exact hx

theorem charge_routing {a d f w v} (h : (charge a d f).run w = .ok ((),v)) :
    v.fam.routing = w.fam.routing := by
  unfold charge at h
  obtain ⟨_,_,hk,hc⟩ := bind_ok_iff.mp h
  obtain ⟨_,rfl⟩ := read_ok.mp hk
  split at hc
  · exact burn_routing hc
  · exact transfer_routing hc

end AdmissionFrame

/-- Even implicit creation with a fee transfer or fee burn and an optional role
    grant leaves the numeric routing context unchanged. -/
theorem admission_routing {a d hint w v} (h : (admit a d hint).run w = .ok ((),v)) :
    v.fam.routing = w.fam.routing := by
  unfold admit at h
  rw [Admission.exec_ok_iff] at h
  split at h
  · rw [h]
  · obtain ⟨_,m,_,fee,_,rfl⟩ := h
    change m.fam.routing = w.fam.routing
    unfold Admission.feeResult at fee
    split at fee
    · rw [fee]
    · exact AdmissionFrame.charge_routing fee

/-- The resolution of an explicit key, an unrestricted asset or a fixed
    non-universal home is independent of any successful hint. A fallback
    to the world route is stable if the source hint agrees with the route. -/
def FixedScope (s : Routing.State) (k : AssetKey) : Prop :=
  k.scope ≠ .global ∨ s.restricted k.definition = false ∨
  (∃ d, Routing.home s k.definition = .ok (some d) ∧ d ≠ Routing.universal) ∨
  (∃ d, Routing.route s = some d ∧ s.worldRoute = some d ∧ d ≠ Routing.universal)

private theorem route_hint {s l k hint d}
    (implicit : k.scope = .global) (route : Routing.route s = some d) (nonzero : d ≠ Routing.universal)
    (selected : Routing.sourceHint s l k = .ok hint) : hint = some d := by
  have active : (some d).any (· != Routing.universal) = true := by simp [nonzero]
  simp only [Routing.sourceHint, implicit, route, active, if_true] at selected
  exact (Except.ok.inj selected).symm

theorem hint_consistent {routing l l' k hint a b}
    (safe : FixedScope routing k)
    (selected : Routing.sourceHint routing l' k = .ok hint)
    (first : Routing.resolve routing l k = .ok a)
    (second : Routing.resolve routing l' k hint = .ok b) : b = a := by
  by_cases named : k.scope ≠ .global
  · exact (explicit_scope second named).trans (explicit_scope first named).symm
  have implicit := Classical.byContradiction (fun h => named h)
  unfold Routing.resolve at first second
  simp only [implicit, bind, Except.bind, pure, Except.pure, check, lookup] at first second
  repeat' first | split at first | split at second | contradiction | cases first; cases second; simp_all [FixedScope]
  rcases safe with ⟨_, home, diff⟩ | ⟨d, route, world, diff⟩
  · grind
  · have agrees := route_hint implicit route diff selected
    simp_all

/-- Re-resolving a successful key cannot further change its scope when
    the routing table stays the same, even if the ledger has changed. -/
theorem resolve_again {routing l l' k hint hint' a b}
    (first : Routing.resolve routing l k hint = .ok a)
    (second : Routing.resolve routing l' a hint' = .ok b) : b = a := by
  by_cases named : a.scope ≠ .global
  · exact explicit_scope second named
  have implicit := Classical.byContradiction (fun h => named h)
  unfold Routing.resolve at first second
  simp only [bind, Except.bind, pure, Except.pure, check, lookup] at first second
  repeat' first | split at first | contradiction | cases first
  all_goals simp_all
  repeat' first | split at second | contradiction | cases second; rfl

private theorem cache_read_route {l s d value t}
    (h : MintCache.read l s d = .ok (value,t)) : t.routing = s.routing := by
  have fromMap (ok : MintCache.fromMap l s d = .ok (value,t)) : t.routing = s.routing := by
    unfold MintCache.fromMap at ok
    split at ok
    · cases ok
      rfl
    · simp only [bind_accepted, pure, Except.pure, Except.ok.injEq] at ok
      obtain ⟨_, _, eq⟩ := ok
      cases eq
      rfl
  unfold MintCache.read at h
  split at h
  · split at h
    · cases h
      unfold MintCache.promote
      split <;> rfl
    · exact fromMap h
  · exact fromMap h

theorem mint_cache_routing {w v d} (ok : (useMintability d).run w = .ok ((),v)) :
    v.fam.routing = w.fam.routing := by
  obtain ⟨s,checked,rfl⟩ := mutate_ok.mp ok
  change MintCache.checkMint w.ledger w.fam d = .ok s at checked
  unfold MintCache.checkMint at checked
  rw [bind_accepted] at checked
  obtain ⟨⟨value,t⟩, read, result⟩ := checked
  have same := cache_read_route read
  change s.routing = w.fam.routing
  cases value <;> simp only [bind_accepted, pure, Except.pure, Except.ok.injEq] at result
  all_goals first
    | cases result <;> exact same
    | obtain ⟨_, _, _, _, eq⟩ := result <;> cases eq <;> exact same

private theorem transfer_ids {w : W} {s t : AssetKey} {q : Nat} {pair : AssetKey × AssetKey}
    (h : checkMovement w s t q = .ok pair) :
    pair.1.account = s.account ∧ pair.1.definition = s.definition ∧
      pair.2.account = t.account ∧ pair.2.definition = t.definition ∧
      (s.scope ≠ .global → pair.1 = s) ∧
      (∀ l k, FixedScope w.fam.routing s →
        Routing.resolve w.fam.routing l s = .ok k → pair.1 = k) := by
  unfold checkMovement at h
  rw [bind_accepted] at h
  obtain ⟨⟨src, dst⟩, route, rest⟩ := h
  simp only [Routing.transferKeys, bind_accepted, pure, Except.pure, Except.ok.injEq] at route
  obtain ⟨_, _, _, selected, a, source, _, _, b, target, eq⟩ := route
  cases eq
  obtain ⟨owner, asset⟩ := Routing.resolve_preserves_identity source
  obtain ⟨recipient, definition⟩ := Routing.resolve_preserves_identity target
  simp only [bind_accepted, pure, Except.pure, Except.ok.injEq] at rest
  repeat' obtain ⟨_, _, rest⟩ := rest
  exact ⟨owner, asset, recipient, definition, explicit_scope source,
    fun _ _ safe first => hint_consistent safe selected first source⟩

theorem prepared_ids {a s t q w plan prepared}
    (h : Prepared a s ⟨t,s.definition,.global⟩ q false
      (ordinaryReceive a ⟨t,s.definition,.global⟩ q) .payment none w plan prepared) :
    plan.source.account = s.account ∧ plan.source.definition = s.definition ∧
    plan.destination.account = t ∧ plan.destination.definition = s.definition ∧ plan.amount = q ∧
    (s.scope ≠ .global → plan.source = s) ∧
    (∀ k, FixedScope w.fam.routing s →
      Routing.resolve w.fam.routing w.ledger s = .ok k → plan.source = k) := by
  obtain ⟨_, m, _, _, _, admitted, movement, _, _, finish⟩ := h
  obtain ⟨owner, asset, recipient, definition, scope, stable⟩ := transfer_ids movement
  unfold ordinaryReceive at admitted
  rw [admission_routing admitted] at stable
  simp only [finishPrepare, bind_accepted, pure, Except.pure, Except.ok.injEq] at finish
  repeat' obtain ⟨_, _, finish⟩ := finish
  exact ⟨owner, asset, recipient, definition, rfl, scope, stable _⟩

/-- The principal observed in the transfer handler uses the requested
    account, recipient, asset and amount. Permission resolution and movement
    resolution are separate. FixedScope suffices to prove exact agreement.
    The balance frame covers the principal step, excluding earlier admission
    and settlement and any later maintenance. -/
theorem transfer_target {a s t q w v}
    (ok : (Transfer.exec a s t q).run w = .ok ((),v))
    (keyed : ∀ m, (ordinaryReceive a ⟨t,s.definition,.global⟩ q).run w = .ok ((),m) →
      Maintenance.Keyed m.fam.maintenance) :
    ∃ (k : AssetKey) (p : Plan) (prepared before after : W),
      Routing.resolve w.fam.routing w.ledger s = .ok k ∧ sourceAuthority w a k = true ∧
      Prepared a s ⟨t,s.definition,.global⟩ q false
        (ordinaryReceive a ⟨t,s.definition,.global⟩ q) .payment none w p prepared ∧
      p.source.account = s.account ∧ p.source.definition = s.definition ∧
      p.destination.account = t ∧ p.destination.definition = s.definition ∧ p.amount = q ∧
      (s.scope ≠ .global → k = s ∧ p.source = s ∧ sourceAuthority w a s = true) ∧
      (FixedScope w.fam.routing s → p.source = k ∧ sourceAuthority w a p.source = true) ∧
      (p.source.scope = k.scope → p.source = k ∧ sourceAuthority w a p.source = true) ∧
      (principal p).run before = .ok ((),after) ∧ before.ledger = prepared.ledger ∧
      aligned before.ledger p = true ∧ after.ledger.supply = before.ledger.supply ∧
      ∀ j, after.ledger.amount j =
        if p.source = p.destination then before.ledger.amount j
        else if j = p.source then before.ledger.amount p.source - q
        else if j = p.destination then before.ledger.amount p.destination + q
        else before.ledger.amount j := by
  obtain ⟨k, resolution, auth⟩ := Transfer.authority _ _ _ _ _ _ ok
  obtain ⟨owner, defn⟩ := Routing.resolve_preserves_identity resolution
  obtain ⟨p, prepared, _, _, _, _, before, after, prep, _, _, _, _, _, applyOk, same, ready⟩ :=
    Transfer.no_stale_fee_delta ok keyed
  obtain ⟨source, asset, dest, target, amount, requested, stable⟩ := prepared_ids prep
  obtain ⟨supply, balances⟩ := principal_conservation applyOk
  refine ⟨k, p, prepared, before, after, resolution, auth, prep, source, asset, dest, target,
    amount, ?_, ?_, ?_, applyOk, same, ready, supply, by rwa [amount] at balances⟩
  · intro namedScope
    have authorized := explicit_scope resolution namedScope
    exact ⟨authorized, requested namedScope, by rwa [authorized] at auth⟩
  · intro safe
    have exactKey := stable k safe resolution
    exact ⟨exactKey, by rwa [exactKey]⟩
  intro scope
  have equal : p.source = k := by
    have a₁ := source.trans owner.symm
    have a₂ := asset.trans defn.symm
    calc
      p.source = ⟨p.source.account, p.source.definition, p.source.scope⟩ := rfl
      _ = ⟨k.account, k.definition, k.scope⟩ := by rw [a₁, a₂, scope]
      _ = k := rfl
  exact ⟨equal, by rwa [equal]⟩

private theorem route_id {w : W} {k s : AssetKey} (h : routedSupply w k = .ok s) :
    s.account = k.account ∧ s.definition = k.definition ∧
      Routing.resolve w.fam.routing w.ledger k = .ok s := by
  simp only [routedSupply, bind_accepted, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨_, _, _, _, r, route, _, _, rfl⟩ := h
  have identity := Routing.resolve_preserves_identity route
  exact ⟨identity.1, identity.2, route⟩

private theorem mint_id {w : W} {k s : AssetKey} {q : Nat} (h : mintPre w k q = .ok s) :
    s.account = k.account ∧ s.definition = k.definition ∧
      Routing.resolve w.fam.routing w.ledger k = .ok s := by
  simp only [mintPre, bind_accepted, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨_, _, r, route, _, _, _, _, _, _, _, _, rfl⟩ := h
  exact route_id route

private theorem credit_id {w : W} {k : AssetKey} {x : AssetKey × Nat × Nat} {q : Nat}
    (h : creditPre w k q = .ok x) :
    x.1.account = k.account ∧ x.1.definition = k.definition ∧
      Routing.resolve w.fam.routing w.ledger k = .ok x.1 := by
  simp only [creditPre, bind_accepted, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨r, route, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  have identity := Routing.resolve_preserves_identity route
  exact ⟨identity.1, identity.2, route⟩

private theorem burn_id {w : W} {k s : AssetKey} {q : Nat}
    (h : ordinaryBurnPre w k q = .ok s) :
    s.account = k.account ∧ s.definition = k.definition ∧
      Routing.resolve w.fam.routing w.ledger k = .ok s := by
  simp only [ordinaryBurnPre, bind_accepted, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨r, route, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  exact route_id route

/-- Both resolutions preserve the requested account and definition. The
    arithmetic is relative to the actual post-admission, post-settlement
    ledger. Earlier fees need not preserve the recipient balance. -/
theorem mint_target {a k q w v} (h : (Mint.exec a k q).run w = .ok ((),v)) :
    supplyAuthority w a k true ∧ q ≠ 0 ∧
    ∃ (r : AssetKey) (m n : W) (x : AssetKey × Nat × Nat) (b : W),
      mintPre w k q = .ok r ∧ (admit a k.account (some (k.definition,q))).run w = .ok ((),m) ∧
      (useMintability k.definition).run m = .ok ((),n) ∧ creditPre n r q = .ok x ∧
      (settle x.1).run n = .ok ((),b) ∧ x.1.account = k.account ∧ x.1.definition = k.definition ∧
      Routing.resolve w.fam.routing w.ledger k = .ok x.1 ∧ (k.scope ≠ .global → x.1 = k) ∧
      v.ledger.supply k.definition = b.ledger.supply k.definition + q ∧
      (∀ d, d ≠ k.definition → v.ledger.supply d = b.ledger.supply d) ∧
      (∀ j, v.ledger.amount j = if j = x.1 then b.ledger.amount j + q else b.ledger.amount j) := by
  obtain ⟨s,m,n,x,b,pre,admitted,token,credit,settled,supply,balance⟩ := Mint.conservation _ _ _ _ _ h
  obtain ⟨account₁, definition₁, firstKey⟩ := mint_id pre
  obtain ⟨account₂, definition₂, nextKey⟩ := credit_id credit
  have frame := (mint_cache_routing token).trans (admission_routing admitted)
  rw [frame] at nextKey
  have stable := resolve_again firstKey nextKey
  have original : Routing.resolve w.fam.routing w.ledger k = .ok x.1 := by rwa [stable]
  have eq := definition₂.trans definition₁
  refine ⟨Mint.authority _ _ _ _ _ h, Mint.positive _ _ _ _ _ h, s, m, n, x, b,
    pre, admitted, token, credit, settled, account₂.trans account₁, eq,
    original, explicit_scope original, ?_, ?_, balance⟩
  · simpa [eq] using supply k.definition
  · intro d ne
    simpa [eq, ne] using supply d

/-- The numeric debit is scoped to the selected account and definition.
    Maintenance may have changed balances before that debit. -/
theorem burn_target {a k q w v} (h : (Burn.exec a k q).run w = .ok ((),v)) :
    supplyAuthority w a k false ∧ v.ledger.supply k.definition + q = w.ledger.supply k.definition ∧
    (∀ d, d ≠ k.definition → v.ledger.supply d = w.ledger.supply d) ∧
    ∃ (s : AssetKey) (m : W), s.account = k.account ∧ s.definition = k.definition ∧
      Routing.resolve w.fam.routing w.ledger k = .ok s ∧ (k.scope ≠ .global → s = k) ∧
      (settle s).run w = .ok ((),m) ∧ v.ledger.amount s + q = m.ledger.amount s ∧
      ∀ j, j ≠ s → v.ledger.amount j = m.ledger.amount j := by
  obtain ⟨_,auth,s,pre,r,m,n,l,second,settled,_,write,observed⟩ := (Burn.ok ..).mp h
  have fixed := (settle_within Effects.transfers rfl rfl r).supply_eq rfl rfl rfl settled
  obtain ⟨_,_,rfl⟩ := mutate_ok.mp observed
  obtain ⟨funded,issued,_,_,_,_,supply,balance⟩ := Ledger.burn_ok write
  obtain ⟨account₁, definition₁, firstKey⟩ := burn_id pre
  simp only [bind_accepted, pure, Except.pure, Except.ok.injEq] at second
  obtain ⟨actual, route, _, _, rfl⟩ := second
  have stable := resolve_again firstKey route
  have original : Routing.resolve w.fam.routing w.ledger k = .ok actual := by rwa [stable]
  obtain ⟨account₂, definition₂⟩ := Iroha.Isi.Asset.Routing.resolve_preserves_identity route
  have eq := definition₂.trans definition₁
  refine ⟨auth, ?_, ?_, _, m, account₂.trans account₁, eq, original, explicit_scope original, settled, ?_, ?_⟩
  · simp only [supply, eq, if_true, fixed]
    rw [eq, fixed] at issued
    omega
  · intro d other
    simp [supply, eq, other, fixed]
  · simp [balance, funded]
  · intro j other
    simp [balance, other]

/-- Applies at the post-admission mintability check. Later calls cannot use
    this token again unless a separate operation changes the policy. -/
theorem last_mint {d w v} (ok : (useMintability d).run w = .ok ((),v))
    (coherent : MintCache.Coherent w.fam) (one : remaining (w.fam.mintability d) = some 1) :
    remaining (v.fam.mintability d) = some 0 ∧
    ∀ next, (useMintability d).run v ≠ .ok ((), next) := by
  obtain ⟨n, hn, step⟩ := token_spent ok coherent one
  have zero : n = 0 := by omega
  subst n
  refine ⟨hn, ?_⟩
  intro next again
  obtain ⟨_, _, impossible⟩ := token_spent again (token_cache_preserved ok coherent) hn
  omega

/-- The scale projection used by asset_scale and checked_asset_scale is
    numeric_scale.unwrap_or(28). The absent *definition* case is separate. -/
def tick (s : NumericSpec) : Nat := 10 ^ (maxScale - s.scale.getD 28)

def floorAmount (s : NumericSpec) (q : Nat) : Nat := (q / tick s) * tick s

private theorem admits_tick (s : NumericSpec) (q : Nat) :
    s.admits q = true ↔ tick s ∣ q := by
  unfold NumericSpec.admits tick
  cases s.scale <;> simp [maxScale, Nat.dvd_iff_mod_eq_zero, Nat.mod_one]

/-- Rounding down to the queried scale gives the greatest admissible
    multiple no larger than the input. No bound on the input is needed for
    this arithmetic statement. Representability is a separate host check. -/
theorem scale_floor (s : NumericSpec) (q : Nat) :
    s.admits (floorAmount s q) = true ∧
    floorAmount s q ≤ q ∧ q < floorAmount s q + tick s ∧
    (∀ x, s.admits x = true → x ≤ q → x ≤ floorAmount s q) ∧
    (floorAmount s q = q ↔ s.admits q = true) := by
  have positive : 0 < tick s := Nat.pow_pos (by decide)
  have remainder := Nat.mod_lt q positive
  have parts := Nat.div_add_mod q (tick s)
  rw [Nat.mul_comm (tick s)] at parts
  unfold floorAmount
  refine ⟨(admits_tick _ _).mpr (Nat.dvd_mul_left _ _), by omega, by omega, ?_, ?_⟩
  · intro x valid small
    have exactX := Nat.div_mul_cancel ((admits_tick s x).mp valid)
    exact exactX ▸ Nat.mul_le_mul_right (tick s) (Nat.div_le_div_right small)
  · rw [admits_tick]
    exact ⟨fun eq => eq ▸ Nat.dvd_mul_left _ _, Nat.div_mul_cancel⟩

def exactPrecision (l : Ledger) (asset : AssetDefId) (q : Nat) : Bool :=
  match l.spec asset with
  | none => false
  | some spec => floorAmount spec q == q

theorem precision_guard (l : Ledger) (asset : AssetDefId) (q : Nat) :
    exactPrecision l asset q = true ↔
      ∃ s, l.spec asset = some s ∧ s.admits q = true := by
  unfold exactPrecision
  cases h : l.spec asset with
  | none => simp
  | some s => simp [(scale_floor s q).2.2.2.2]

/-- Missing definitions and inexact amounts rejected by this guard cannot
    succeed at any of the three native ledger operations in that snapshot. -/
theorem precision_required {l : Ledger} {k : AssetKey} {q : Nat}
    (bad : exactPrecision l k.definition q = false) (v : Ledger) (other : AssetKey) :
    l.move k other q ≠ .ok v ∧ l.burn k q ≠ .ok v ∧ l.mint k q ≠ .ok v := by
  have denied : ¬ ∃ s, l.spec k.definition = some s ∧ s.admits q = true := by
    rw [← precision_guard, bad]
    decide
  exact ⟨fun ok => denied (Ledger.move_ok ok).2.2.2.2.1,
    fun ok => denied (Ledger.burn_ok ok).2.2.2.1, fun ok => denied (Ledger.mint_ok ok).2.1⟩

/-- The funding helper tests powers of ten removed from the mantissa.
    Iroha enumerates fractional scales in the opposite order. -/
theorem canonical_funding_amount (q : Nat) :
    representable q = true ↔ ∃ places : Nat, places ≤ 28 ∧
      q % 10 ^ places = 0 ∧ q / 10 ^ places ≤ maxMantissa := by
  unfold representable
  simp only [List.any_eq_true, List.mem_range, fitsAt, maxScale, Bool.and_eq_true,
    beq_iff_eq, Nat.ble_eq]
  constructor
  · rintro ⟨s, _, divides, bound⟩
    exact ⟨28 - s, Nat.sub_le _ _, divides, bound⟩
  · rintro ⟨p, hp, divides, bound⟩
    refine ⟨28 - p, by omega, ?_⟩
    rw [Nat.sub_sub_self hp]
    exact ⟨divides, bound⟩

/-- Exact decimal division at the rate sites. A bounded whole numerator
    divided by 10^4 (basis points) or 10^6 (pips or auction ticks) has a
    unique exact result in canonical units. This covers every s up to 28. -/
theorem exact_rate (n s : Nat) (bound : n ≤ maxMantissa) (scale : s ≤ 28) :
    let q := n * 10 ^ (28 - s)
    representable q = true ∧ q * 10 ^ s = n * 10 ^ 28 ∧
    ∀ r, r * 10 ^ s = n * 10 ^ 28 → r = q := by
  have factor : 0 < 10 ^ (28 - s) := Nat.pow_pos (by decide)
  have exactProduct : n * 10 ^ (28 - s) * 10 ^ s = n * 10 ^ 28 := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel scale]
  refine ⟨(canonical_funding_amount _).mpr ⟨28 - s, by omega,
    Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left _ _), ?_⟩, exactProduct, ?_⟩
  · rwa [Nat.mul_div_cancel _ factor]
  · intro r eq
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 10)) (eq.trans exactProduct.symm)

/-- Perps converts an integer (s = 0), farms a decimal. Both reject
    negative inputs. A successful value is in Iroha's canonical units. -/
def quantityOfSigned (m : Int) (s : Nat) : Option Nat :=
  if m < 0 then none else some (m.toNat * 10 ^ (28 - s))

/-- For canonical signed inputs, there is no additional failure or rounding.
    A finer asset scale always admits the exact result. Coarser scales can
    admit it too when the mantissa has sufficient trailing zeroes. -/
theorem signed_conversion (m : Int) (s : Nat) (scale : s ≤ 28)
    (bound : m ≤ (maxMantissa : Int)) :
    (quantityOfSigned m s = none ↔ m < 0) ∧
    ∀ q, quantityOfSigned m s = some q →
      representable q = true ∧ (q / 10 ^ (28 - s) : Nat) = m.toNat ∧
      (q : Int) = m * (10 : Int) ^ (28 - s) ∧
      ∀ spec : NumericSpec, s ≤ spec.scale.getD 28 → spec.admits q = true := by
  unfold quantityOfSigned
  split
  · rename_i neg
    simp [neg]
  · rename_i nonneg
    refine ⟨by simp [nonneg], ?_⟩
    intro q ok
    cases ok
    have recover := Nat.mul_div_cancel m.toNat (Nat.pow_pos (n := 28 - s) (by decide : 0 < 10))
    refine ⟨(canonical_funding_amount _).mpr ⟨28 - s, by omega, Nat.mod_eq_zero_of_dvd
      (Nat.dvd_mul_left _ _), by rw [recover]; omega⟩, recover, ?_, ?_⟩
    · simp [Int.toNat_of_nonneg (Int.not_lt.mp nonneg)]
    · intro spec fits
      apply (admits_tick _ _).mpr
      unfold tick maxScale
      exact Nat.dvd_trans (Nat.pow_dvd_pow 10 (by omega : 28 - spec.scale.getD 28 ≤ 28 - s))
        (Nat.dvd_mul_left _ _)

/-- Rounding a signed decimal to either adjacent integer (or leaving an
    exact one unchanged) cannot exceed the signed 512-bit domain. Includes
    both tie directions and truncation, with no symmetry assumption about
    the two endpoints of the signed range. -/
theorem whole_in_range (m r : Int) (s : Nat)
    (lo : -(maxMantissa : Int) - 1 ≤ m) (hi : m ≤ (maxMantissa : Int))
    (lower : (r - 1) * (10 : Int) ^ s < m)
    (upper : m < (r + 1) * (10 : Int) ^ s) :
    -(maxMantissa : Int) - 1 ≤ r ∧ r ≤ (maxMantissa : Int) := by
  have factor : (1 : Int) ≤ 10 ^ s := Int.pow_pos (by decide)
  constructor
  · apply Int.le_of_not_gt
    intro h
    have hmul := Int.mul_le_mul_of_nonneg_left factor (by omega : 0 ≤ -(r + 1))
    rw [Int.mul_one, Int.neg_mul] at hmul
    omega
  · apply Int.le_of_not_gt
    intro h
    have hmul := Int.mul_le_mul_of_nonneg_left factor (by omega : 0 ≤ r - 1)
    rw [Int.mul_one] at hmul
    omega

/-- Bootstrap funding uses the positive shortfall in canonical units. The
    current balance is sampled before the operation. This excludes concurrent
    changes, fees and any other movements on the receiving account. -/
theorem top_up_exact {spec : NumericSpec} {minimum current : Nat}
    (target : spec.admits minimum = true) (balance : spec.admits current = true)
    (canonical : representable minimum = true)
    (fits : representable (minimum - current) = true) :
    let q := minimum - current
    spec.admits q = true ∧ (0 < q ↔ current < minimum) ∧
    current + q = max current minimum ∧ minimum - (current + q) = 0 ∧
    (∀ a, minimum ≤ current + a → q ≤ a) ∧
    (current < minimum → checkedSub minimum current = some q ∧
        checkedAdd current q = some minimum) := by
  dsimp only
  refine ⟨NumericSpec.admits_sub target balance, by omega, by omega, by omega,
    fun a h => by omega, ?_⟩
  intro low
  have exactSum : current + (minimum - current) = minimum := by omega
  exact ⟨checkedSub_eq_some.mpr ⟨Nat.le_of_lt low, fits, rfl⟩,
    checkedAdd_eq_some.mpr ⟨by rwa [exactSum], exactSum.symm⟩⟩

/-! ## Attribution of a user's losses across successful handlers -/
namespace Principal

/-- Only a principal transfer or burn decreasing the selected key is
    invoiced here. The authorization state is the handler's *own* entry
    world, not an arbitrary fixed permission snapshot for the batch. -/
structure Charge where
  entry : W
  actor : AccountId
  request : AssetKey
  amount : Nat
  burn : Bool

/-- Transfer checks occur at a resolved key, burn checks at the requested
    key. Neither is silently substituted by the final debited key. -/
def Authorized (k : AssetKey) (c : Charge) : Prop :=
  c.amount ≠ 0 ∧ c.request.account = k.account ∧ c.request.definition = k.definition ∧
    if c.burn then
      Routing.resolve c.entry.fam.routing c.entry.ledger c.request = .ok k ∧
      supplyAuthority c.entry c.actor c.request false = true
    else
      ∃ checked, Routing.resolve c.entry.fam.routing c.entry.ledger c.request = .ok checked ∧
        sourceAuthority c.entry c.actor checked = true ∧
        (FixedScope c.entry.fam.routing c.request → checked = k)

def charged (k : AssetKey) (x y : W) (c : Charge) (tail : List Charge) :=
  if y.ledger.amount k < x.ledger.amount k then c :: tail else tail

def loss (k : AssetKey) (x y : W) := x.ledger.amount k - y.ledger.amount k

/-- One principal effect, between the actual handler's admission and
    post-operation windows. Registrations are ledger-neutral and omitted. -/
structure Window where
  entry : W
  before : W
  after : W
  last : W
  actor : AccountId
  request : AssetKey
  operation : LedgerEvent

def Window.Valid (r : Window) : Prop :=
  (∀ k, r.after.ledger.amount k + debit r.before.ledger k r.operation =
    r.before.ledger.amount k + credit r.before.ledger k r.operation) ∧
  match r.operation with
  | .move s _ q => Authorized s ⟨r.entry,r.actor,r.request,q,false⟩
  | .burn s q => q ≠ 0 → Authorized s ⟨r.entry,r.actor,r.request,q,true⟩
  | .mint t q => q ≠ 0 ∧ supplyAuthority r.entry r.actor r.request true ∧
      Routing.resolve r.entry.fam.routing r.entry.ledger r.request = .ok t
  | _ => False

/-- Link an invoice to successful native handler windows and the *same*
    concatenated ledger trace. Count the net decrease separately before
    and after the transfer principal. Mint and burn have an earlier window
    only, as their final observation is ledger-neutral. These extra amounts
    are net losses (admission, settlement, post-transfer controls), not a
    claim that individual fees are authorized by the principal permission. -/
inductive Lines (k : AssetKey) : Ledger → List LedgerEvent → Ledger → List Charge → Nat → List Window → Prop
  | empty (l) : Lines k l [] l [] 0 []
  | send {a s t q w u es v cs extra rows p prepared call entered r n x y z}
      (ok : (Transfer.exec a s t q).run w = .ok ((),u))
      (prep : Prepared a s ⟨t,s.definition,.global⟩ q false
        (ordinaryReceive a ⟨t,s.definition,.global⟩ q) .payment none w p prepared)
      (hash : lookup prepared.fam.callHash .policy = .ok call)
      (reserved : ReservedFor a call p prepared entered)
      (record : Recorded p entered r)
      (source : (settle p.source).run r = .ok ((),n))
      (dest : (settle p.destination).run n = .ok ((),x))
      (pay : (principal p).run x = .ok ((),y))
      (persist : (persistPlan p).run y = .ok ((),z)) (out : u.ledger = z.ledger)
      (valid : Window.Valid ⟨w,x,y,u,a,s,.move p.source p.destination q⟩)
      (tail : Lines k u.ledger es v cs extra rows) :
      Lines k w.ledger ((Transfer.exec a s t q).trace w ++ es) v
        (charged k x y ⟨w,a,s,q,false⟩ cs) (loss k w x + loss k y u + extra)
        (⟨w,x,y,u,a,s,.move p.source p.destination q⟩ :: rows)
  | mint {a s q w u es v cs extra rows r m n pair x}
      (ok : (Mint.exec a s q).run w = .ok ((),u))
      (pre : mintPre w s q = .ok r)
      (admitted : (admit a s.account (some (s.definition,q))).run w = .ok ((),m))
      (token : (useMintability s.definition).run m = .ok ((),n))
      (credit : creditPre n r q = .ok pair)
      (settled : (settle pair.1).run n = .ok ((),x))
      (valid : Window.Valid ⟨w,x,u,u,a,s,.mint pair.1 q⟩)
      (tail : Lines k u.ledger es v cs extra rows) :
      Lines k w.ledger ((Mint.exec a s q).trace w ++ es) v cs (loss k w x + extra)
        (⟨w,x,u,u,a,s,.mint pair.1 q⟩ :: rows)
  | burn {a s q w u es v cs extra rows src x}
      (ok : (Burn.exec a s q).run w = .ok ((),u))
      (route : Routing.resolve w.fam.routing w.ledger s = .ok src)
      (settled : (settle src).run w = .ok ((),x))
      (valid : Window.Valid ⟨w,x,u,u,a,s,.burn src q⟩)
      (tail : Lines k u.ledger es v cs extra rows) :
      Lines k w.ledger ((Burn.exec a s q).trace w ++ es) v
        (charged k x u ⟨w,a,s,q,true⟩ cs) (loss k w x + extra)
        (⟨w,x,u,u,a,s,.burn src q⟩ :: rows)
  | register {a i w u es v cs extra rows}
      (ok : (ordinary a i).run w = .ok ((),u)) (tail : Lines k u.ledger es v cs extra rows) :
      Lines k w.ledger ((ordinary a i).trace w ++ es) v cs extra rows
  | registerSpace {a i id w u es v cs extra rows}
      (ok : (direct a i id).run w = .ok ((),u)) (tail : Lines k u.ledger es v cs extra rows) :
      Lines k w.ledger ((direct a i id).trace w ++ es) v cs extra rows

def Invoice (k : AssetKey) (l : Ledger) (es : List LedgerEvent) (v : Ledger)
    (cs : List Charge) (extra : Nat) : Prop :=
  ∃ rows, Lines k l es v cs extra rows

def Bounds (k : AssetKey) (l v : Ledger) (cs : List Charge) (extra : Nat) :=
  l.amount k ≤ v.amount k + extra + (cs.map Charge.amount).sum ∧
    ∀ c ∈ cs, Authorized k c

private theorem prepend {k : AssetKey} {w x y u : W} {v : Ledger} {cs extra}
    (c : Charge) (later : Bounds k u.ledger v cs extra)
    (attributed : y.ledger.amount k < x.ledger.amount k →
      x.ledger.amount k = y.ledger.amount k + c.amount ∧ Authorized k c) :
    Bounds k w.ledger v (charged k x y c cs) (loss k w x + loss k y u + extra) := by
  obtain ⟨le, reasons⟩ := later
  unfold charged Bounds loss
  split
  · rename_i drop
    obtain ⟨eq, auth⟩ := attributed drop
    simp only [List.map_cons, List.sum_cons, List.forall_mem_cons]
    exact ⟨by omega, auth, reasons⟩
  · exact ⟨by omega, reasons⟩

private theorem principal_funded {p x y} (h : (principal p).run x = .ok ((),y)) :
    p.amount ≤ x.ledger.amount p.source := by
  unfold principal at h
  simp only [bind_ok_iff, view_ok_iff, readResult_ok, require_ok_iff, move_ok_iff] at h
  obtain ⟨_,_,⟨_,rfl⟩,_,_,⟨_,rfl⟩,_,_,⟨_,rfl⟩,_,_,⟨_,step,_⟩,_⟩ := h
  exact (Ledger.move_ok step).2.1

/-- Every actual handler batch admits a decomposition, with no assumptions
    on the disabled permissions, wallet history or total auxiliary debits.
    The bound is on one balance key, including its scope. -/
theorem user_principal {l es v} (h : Batch l es v) (k : AssetKey) :
    ∃ cs extra, Invoice k l es v cs extra ∧ Bounds k l v cs extra := by
  induction h with
  | empty => exact ⟨[],0,⟨[],.empty _⟩,by simp [Bounds]⟩
  | @cons σ p w u es v handler ok tail ih =>
    obtain ⟨cs,extra,⟨rows,bills⟩,bound⟩ := ih
    cases handler with
    | register =>
      refine ⟨cs,extra,⟨rows,.register ok bills⟩,?_,bound.2⟩
      simpa only [Ledger.amount, (Iroha.Isi.Registry.LifecycleDefinition.ordinary_conserves ok).1] using bound.1
    | registerSpace =>
      refine ⟨cs,extra,⟨rows,.registerSpace ok bills⟩,?_,bound.2⟩
      simpa only [Ledger.amount, (Iroha.Isi.Registry.LifecycleDefinition.direct_conserves ok).1] using bound.1
    | mint =>
      obtain ⟨auth,pos,_,_,_,pair,x,pre,adm,token,ready,settled,_,_,route,_,_,_,balance⟩ := mint_target ok
      refine ⟨_,_,⟨_,.mint ok pre adm token ready settled ⟨?_,pos,auth,route⟩ bills⟩,?_,bound.2⟩
      · intro j
        by_cases same : j = pair.1 <;> simp [balance,debit,credit,same]
      have le := bound.1
      rw [balance k] at le
      unfold loss
      split at le <;> omega
    | burn a s q =>
      obtain ⟨auth,_,_,src,x,account,asset,route,_,settled,debit,other⟩ := burn_target ok
      refine ⟨_,_,⟨_,.burn ok route settled ⟨?_,fun nz =>
        ⟨nz,account.symm,asset.symm,route,auth⟩⟩ bills⟩,?_⟩
      · intro j
        by_cases same : j = src
        · subst j
          simpa [SoraSwap.Native.debit,credit] using debit
        · simp [SoraSwap.Native.debit,credit,same,other j same]
      have append := prepend (w := w) (x := x) (y := u) ⟨w,a,s,q,true⟩ bound
      simp only [loss, Nat.sub_self, Nat.add_zero] at append
      apply append
      intro drop
      by_cases same : k = src
      · subst k
        exact ⟨debit.symm, by simp only; omega, account.symm, asset.symm, route, auth⟩
      rw [other k same] at drop
      omega
    | send a s t q =>
      obtain ⟨_,p,prepared,call,_,prep,hash,wrapped⟩ := (Transfer.ok ..).mp ok
      obtain ⟨flushed,reserved,occ,z,flush,reserve,body,out⟩ := wrapped
      obtain ⟨r,n,x,y,record,src,dst,pay,persist⟩ := applyPlan_window body
      obtain ⟨source,asset,_,_,amount,_,stable⟩ := prepared_ids prep
      obtain ⟨checked,route,auth⟩ := Transfer.authority _ _ _ _ _ _ ok
      have grant : Authorized p.source ⟨w,a,s,q,false⟩ :=
        ⟨Transfer.positive ok,source.symm,asset.symm,checked,route,auth,fun fixed => (stable _ fixed route).symm⟩
      refine ⟨_,_,⟨_,.send ok prep hash ⟨flushed,reserved,occ,flush,reserve,rfl⟩
        record src dst pay persist (by rw [out]) ⟨?_,grant⟩ bills⟩,?_⟩
      · intro j
        have balance := (principal_conservation pay).2 j
        have funded := principal_funded pay
        rw [amount] at balance funded
        by_cases same : p.source = p.destination
        · simp [debit,credit,balance,same]
        by_cases src : j = p.source
        · subst j
          simp [debit,credit,balance,same,Nat.sub_add_cancel funded]
        by_cases dst : j = p.destination
        · subst j
          simp [debit,credit,balance,same,Ne.symm same]
        · simp [debit,credit,balance,same,src,dst]
      apply prepend _ bound
      intro drop
      have balance := (principal_conservation pay).2 k
      rw [balance] at drop
      split at drop <;> try omega
      split at drop
      · next same =>
        subst k
        have funded := principal_funded pay
        rw [if_neg (by assumption), if_pos rfl] at balance
        exact ⟨by change x.ledger.amount p.source = y.ledger.amount p.source + q; omega,grant⟩
      split at drop
      · next same => rw [same] at drop; omega
      · omega

/-- The full set of authority alternatives for a user principal loss.
    A token may be held directly or via a role. The exact transfer token uses
    the resolved permission key. An exact burn token uses the submitted key. -/
def Privileged (k : AssetKey) (c : Charge) : Prop :=
  c.actor = k.account ∨
    if c.burn then
      c.entry.fam.maintenance.controls.genesis = true ∨
      c.entry.fam.maintenance.controls.owner k.definition = some c.actor ∨
      c.entry.authz.holds c.actor ⟨"CanBurnAsset",tokenKey c.request⟩ = true ∨
      c.entry.authz.holds c.actor ⟨"CanBurnAssetWithDefinition",[k.definition.id]⟩ = true
    else
      ∃ checked, Routing.resolve c.entry.fam.routing c.entry.ledger c.request = .ok checked ∧
        checked.account = k.account ∧ checked.definition = k.definition ∧
        (c.entry.authz.holds c.actor ⟨"CanTransferAsset",tokenKey checked⟩ = true ∨
         c.entry.authz.holds c.actor ⟨"CanTransferAssetWithDefinition",[k.definition.id]⟩ = true)

theorem privilege {k c} (h : Authorized k c) : Privileged k c := by
  obtain ⟨_,account,asset,auth⟩ := h
  by_cases self : c.actor = k.account
  · exact .inl self
  apply Or.inr
  split at auth
  · next burn =>
    rw [if_pos burn]
    have enabled := auth.2
    simp [supplyAuthority, account, asset, Ne.symm self] at enabled
    rcases enabled with (g | o) | ⟨_,h⟩
    · exact .inl g
    · exact .inr (.inl o)
    · exact .inr (.inr h)
  · next send =>
    rw [if_neg send]
    obtain ⟨p,resolved,permission,_⟩ := auth
    obtain ⟨owner,definition⟩ := Routing.resolve_preserves_identity resolved
    rw [account] at owner
    rw [asset] at definition
    refine ⟨p,resolved,owner,definition,?_⟩
    simp [sourceAuthority, owner, definition, self, Option.any] at permission
    simp [Authz.holds]
    rcases permission with ⟨_,grant⟩ | ⟨r,member,grant⟩
    · exact grant.imp Or.inl Or.inl
    cases lookup : c.entry.authz.rolePerms r with
    | none => simp [lookup] at grant
    | some ps =>
      simp [lookup] at grant
      rcases grant with exactToken | broad
      · exact Or.inl (Or.inr ⟨r,member,by simp [lookup,exactToken]⟩)
      · exact Or.inr (Or.inr ⟨r,member,by simp [lookup,broad]⟩)

/-- Without any of these privileges in the actual charging snapshots, only
    the separately accounted non-principal windows can explain a loss. -/
theorem loss_requires_privilege {k l v cs extra} (h : Bounds k l v cs extra)
    (lost : v.amount k + extra < l.amount k) :
    ∃ c ∈ cs, Authorized k c ∧ Privileged k c := by
  cases cs with
  | nil =>
    have le := h.1
    simp at le
    omega
  | cons c rest =>
    have grant := h.2 c List.mem_cons_self
    exact ⟨c,List.mem_cons_self,grant,privilege grant⟩


/-- For any group of keys, keep net gains and losses during each
    non-principal window separate from the principal postings. -/
def paid (keys : List AssetKey) (r : Window) :=
  outgoing keys r.before.ledger r.operation

def received (keys : List AssetKey) (r : Window) :=
  incoming keys r.before.ledger r.operation

def otherLoss (keys : List AssetKey) (r : Window) :=
  (holdings keys r.entry.ledger - holdings keys r.before.ledger) +
    (holdings keys r.after.ledger - holdings keys r.last.ledger)

def otherGain (keys : List AssetKey) (r : Window) :=
  (holdings keys r.before.ledger - holdings keys r.entry.ledger) +
    (holdings keys r.last.ledger - holdings keys r.after.ledger)

structure Statement (l v : Ledger) (rows : List Window) : Prop where
  valid : ∀ r ∈ rows, r.Valid
  balance : ∀ keys,
    holdings keys v + (rows.map (paid keys)).sum + (rows.map (otherLoss keys)).sum =
    holdings keys l + (rows.map (received keys)).sum + (rows.map (otherGain keys)).sum

private theorem extend {r : Window} {v rows} (ok : r.Valid)
    (later : Statement r.last.ledger v rows) :
    Statement r.entry.ledger v (r :: rows) := by
  refine ⟨List.forall_mem_cons.mpr ⟨ok,later.valid⟩,?_⟩
  intro keys
  have now := group_delta (l := r.before.ledger) (v := r.after.ledger)
    (e := r.operation) keys ok.1
  change holdings keys r.after.ledger + paid keys r =
    holdings keys r.before.ledger + received keys r at now
  have rest := later.balance keys
  simp only [List.map_cons,List.sum_cons]
  have debitEq : otherLoss keys r =
      (holdings keys r.entry.ledger - holdings keys r.before.ledger) +
      (holdings keys r.after.ledger - holdings keys r.last.ledger) := rfl
  have creditEq : otherGain keys r =
      (holdings keys r.before.ledger - holdings keys r.entry.ledger) +
      (holdings keys r.last.ledger - holdings keys r.after.ledger) := rfl
  omega

/-- The same handler windows balance every portfolio of scopes and accounts. -/
theorem statement {k l es v cs extra rows} (lines : Lines k l es v cs extra rows) :
    Statement l v rows := by
  induction lines with
  | empty => exact ⟨by simp,fun _ => rfl⟩
  | send _ _ _ _ _ _ _ _ _ _ valid _ ih => exact extend valid ih
  | mint _ _ _ _ _ _ valid _ ih => exact extend valid ih
  | burn _ _ _ valid _ ih => exact extend valid ih
  | @register a i w u _ _ _ _ _ ok _ ih =>
    have same : u.ledger.amount = w.ledger.amount := by
      funext j
      simp only [Ledger.amount,(Iroha.Isi.Registry.LifecycleDefinition.ordinary_conserves ok).1]
    exact ⟨ih.valid,fun keys => by simpa only [holdings,same] using ih.balance keys⟩
  | @registerSpace a i id w u _ _ _ _ _ ok _ ih =>
    have same : u.ledger.amount = w.ledger.amount := by
      funext j
      simp only [Ledger.amount,(Iroha.Isi.Registry.LifecycleDefinition.direct_conserves ok).1]
    exact ⟨ih.valid,fun keys => by simpa only [holdings,same] using ih.balance keys⟩

/-- A positive group payment uses the exact charged key. A transfer
    landing anywhere else within the group cannot be its witness. -/
def Payment (keys : List AssetKey) (r : Window) : Prop :=
  ∃ k ∈ keys, ∃ q burn,
    0 < q ∧ paid keys r = q ∧
    (if burn then r.operation = .burn k q
     else ∃ dest, dest ∉ keys ∧ r.operation = .move k dest q) ∧
    Authorized k ⟨r.entry,r.actor,r.request,q,burn⟩ ∧
    Privileged k ⟨r.entry,r.actor,r.request,q,burn⟩

theorem payment {keys : List AssetKey} (unique : keys.Nodup) {r : Window}
    (ok : r.Valid) (pos : 0 < paid keys r) : Payment keys r := by
  have grant := ok.2
  unfold paid at pos
  cases event : r.operation <;> rw [event] at grant pos
  case move src dst q =>
    have eq := (outgoing_principal keys unique r.before.ledger src dst q).1
    rw [eq] at pos
    split at pos
    · next h =>
      exact ⟨src,h.1,q,false,pos,by rw [paid,event,eq,if_pos h],
        ⟨dst,h.2,event⟩,grant,privilege grant⟩
    · omega
  case burn src q =>
    have eq := (outgoing_principal keys unique r.before.ledger src src q).2.2.1
    rw [eq] at pos
    split at pos
    · next h =>
      have auth := grant (Nat.ne_of_gt pos)
      exact ⟨src,h,q,true,pos,by rw [paid,event,eq,if_pos h],event,auth,privilege auth⟩
    · omega
  case mint dst q =>
    rw [(outgoing_principal keys unique r.before.ledger dst dst q).2.2.2] at pos
    omega
  all_goals contradiction

/-- Incoming principal is either a routed mint or a transfer from
    outside the group. It excludes the other gains in the statement. -/
def Receipt (keys : List AssetKey) (r : Window) : Prop :=
  ∃ t ∈ keys, ∃ q, 0 < q ∧ received keys r = q ∧
    ((r.operation = .mint t q ∧ supplyAuthority r.entry r.actor r.request true ∧
       Routing.resolve r.entry.fam.routing r.entry.ledger r.request = .ok t) ∨
     ∃ s, s ∉ keys ∧ r.operation = .move s t q ∧
       Authorized s ⟨r.entry,r.actor,r.request,q,false⟩ ∧
       Privileged s ⟨r.entry,r.actor,r.request,q,false⟩)

theorem receipt {keys : List AssetKey} (unique : keys.Nodup) {r : Window}
    (ok : r.Valid) (pos : 0 < received keys r) : Receipt keys r := by
  have grant := ok.2
  have zeros : (keys.map fun _ => (0 : Nat)).sum = 0 := by
    suffices ∀ ks : List AssetKey, (ks.map fun _ => (0 : Nat)).sum = 0 from this keys
    intro ks
    induction ks <;> simp_all
  cases event : r.operation
  case move s t q =>
    rw [event] at grant
    have eq : received keys r = (if t ∈ keys ∧ s ∉ keys then q else 0) := by
      simp only [received,event,incoming,postings,debit,credit,at_key keys unique]
      by_cases dest : t ∈ keys <;> by_cases src : s ∈ keys <;> simp [src,dest]
    rw [eq] at pos
    split at pos
    · next h =>
      exact ⟨t,h.1,q,pos,by rw [eq,if_pos h],.inr ⟨s,h.2,event,grant,privilege grant⟩⟩
    · omega
  case mint t q =>
    rw [event] at grant
    have eq : received keys r = (if t ∈ keys then q else 0) := by
      simp [received,event,incoming,postings,debit,credit,at_key keys unique,zeros]
    rw [eq] at pos
    split at pos
    · next h =>
      exact ⟨t,h,q,pos,by rw [eq,if_pos h],.inl ⟨event,grant.2⟩⟩
    · omega
  case burn =>
    simp [received,event,incoming,postings,credit,zeros] at pos
  all_goals rw [event] at grant; contradiction

private theorem positive_row {rows : List Window} {metric : Window → Nat}
    (pos : 0 < (rows.map metric).sum) : ∃ r ∈ rows, 0 < metric r := by
  induction rows with
  | nil => cases pos
  | cons r rest ih =>
    rw [List.map_cons,List.sum_cons] at pos
    by_cases first : 0 < metric r
    · exact ⟨r,.head _,first⟩
    obtain ⟨s,mem,more⟩ := ih (by omega)
    exact ⟨s,.tail _ mem,more⟩

/-- One history justifies both a single balance key's earlier invoice
    and the group statements for all choices of keys after execution. -/
theorem portfolio {l es v} (batch : Batch l es v) (k : AssetKey) :
    ∃ cs extra rows, Lines k l es v cs extra rows ∧ Bounds k l v cs extra ∧
      Statement l v rows ∧ ∀ keys : List AssetKey, keys.Nodup →
        (∀ r ∈ rows, 0 < paid keys r → Payment keys r) ∧
        (∀ r ∈ rows, 0 < received keys r → Receipt keys r) ∧
        (holdings keys v + (rows.map (otherLoss keys)).sum < holdings keys l →
          ∃ r ∈ rows, Payment keys r) ∧
        (holdings keys l + (rows.map (otherGain keys)).sum < holdings keys v →
          ∃ r ∈ rows, Receipt keys r) := by
  obtain ⟨cs,extra,⟨rows,lines⟩,bounds⟩ := user_principal batch k
  have totals := statement lines
  refine ⟨cs,extra,rows,lines,bounds,totals,?_⟩
  intro keys unique
  have source := fun r mem => payment unique (totals.valid r mem)
  have destination := fun r mem => receipt unique (totals.valid r mem)
  have balance := totals.balance keys
  refine ⟨source,destination,?_,?_⟩
  · intro lost
    obtain ⟨r,mem,pos⟩ := positive_row (rows := rows) (metric := paid keys) (by omega)
    exact ⟨r,mem,source r mem pos⟩
  · intro gained
    obtain ⟨r,mem,pos⟩ := positive_row (rows := rows) (metric := received keys) (by omega)
    exact ⟨r,mem,destination r mem pos⟩

end Principal

namespace Launchpad
open Principal

/- The ordered handler calls of SaleFactory.create_token_sale. Quantities
   use the ledger's 10⁻²⁸ units. The caller supplies the decoded arguments,
   the registration-to-numeric handoff and success of the actual calls.
   There is no additional family handoff between mint and transfer. -/
structure Terms where
  actor : AccountId
  token : Input
  factory : AccountId
  treasury : AccountId
  initial : Nat
  claims : Nat
  seed : Nat

def Terms.source (c : Terms) : AssetKey := ⟨c.factory,c.token.id,.global⟩
def Terms.destination (c : Terms) : AssetKey := ⟨c.treasury,c.token.id,.global⟩
def Terms.surplus (c : Terms) := c.initial - c.claims - c.seed

def Terms.receiveMint (c : Terms) :=
  admit c.actor c.factory (some (c.token.id,c.initial))

def Terms.send (c : Terms) :=
  Transfer.exec c.actor c.source c.treasury c.surplus

structure States where
  start : World Iroha.Isi.Registry.LifecycleDefinition.State
  registered : World Iroha.Isi.Registry.LifecycleDefinition.State
  entry : W
  minted : W
  final : W

structure Success (c : Terms) (x : States) : Prop where
  inventory : c.claims + c.seed ≤ c.initial
  separate : c.factory ≠ c.treasury
  live : x.start.fam.geometry.context.genesis = false
  register : (ordinary c.actor c.token).run x.start = .ok ((),x.registered)
  handoff : x.entry.ledger = x.registered.ledger
  unpartitioned : c.token.partitioned = false
  policy : x.entry.fam.routing.restricted c.token.id = c.token.partitioned
  mint : (Mint.exec c.actor c.source c.initial).run x.entry = .ok ((),x.minted)
  finish : if c.surplus > 0 then c.send.run x.minted = .ok ((),x.final)
    else x.final = x.minted

def tailEvents (c : Terms) (x : States) :=
  if c.surplus > 0 then c.send.trace x.minted else []

def events (c : Terms) (x : States) :=
  (ordinary c.actor c.token).trace x.start ++
    ((Mint.exec c.actor c.source c.initial).trace x.entry ++ tailEvents c x)

/-- Admission of the mint recipient can burn a fee. The transfer handler
    can also burn a fee and has no mint effect. -/
def burns (c : Terms) (x : States) (d : AssetDefId) :=
  burnedBy d (c.receiveMint.trace x.entry) + burnedBy d (tailEvents c x)

def moves (c : Terms) : List LedgerEvent :=
  if c.surplus > 0 then [.move c.source c.destination c.surplus] else []

def allocation (c : Terms) (k : AssetKey) :=
  (if k = c.source then c.claims + c.seed else 0) +
  (if k = c.destination then c.surplus else 0)

theorem globalKey {s l a d hint k} (policy : s.restricted d = false)
    (ok : Routing.resolve s l ⟨a,d,.global⟩ hint = .ok k) :
    k = ⟨a,d,.global⟩ := by
  simp only [Routing.resolve, policy, Bool.false_eq_true, if_false, bind_accepted,
    pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_,_,_,_,_,_,eq⟩ := ok
  exact eq.symm

theorem mint_routing {a k q w v}
    (ok : (Mint.exec a k q).run w = .ok ((),v)) : v.fam.routing = w.fam.routing := by
  obtain ⟨_,_,_,_,_,_,receive,_,token,_,_,_,_,settled,_,_,observe⟩ := (Mint.ok ..).mp ok
  exact (AdmissionFrame.observe_routing observe).trans
    ((AdmissionFrame.settle_routing settled).trans
      ((mint_cache_routing token).trans (admission_routing receive)))

theorem plan_keys {a f t d q w p v}
    (policy : w.fam.routing.restricted d = false)
    (prep : Prepared a ⟨f,d,.global⟩ ⟨t,d,.global⟩ q false
      (ordinaryReceive a ⟨t,d,.global⟩ q) .payment none w p v) :
    p.source = ⟨f,d,.global⟩ ∧ p.destination = ⟨t,d,.global⟩ ∧ p.amount = q := by
  obtain ⟨_,m,_,_,_,receive,movement,_,_,finish⟩ := prep
  have same := (congrArg (fun s : Routing.State => s.restricted d)
    (admission_routing receive)).trans policy
  unfold checkMovement at movement
  rw [bind_accepted] at movement
  obtain ⟨⟨src,dst⟩,route,rest⟩ := movement
  simp only [Routing.transferKeys,bind_accepted,pure,Except.pure,Except.ok.injEq] at route
  obtain ⟨_,_,_,_,_,source,_,_,_,target,eq⟩ := route
  cases eq
  simp only [bind_accepted,pure,Except.pure,Except.ok.injEq] at rest
  repeat' obtain ⟨_,_,rest⟩ := rest
  simp only [finishPrepare,bind_accepted,pure,Except.pure,Except.ok.injEq] at finish
  repeat' obtain ⟨_,_,finish⟩ := finish
  exact ⟨globalKey same source,globalKey same target,rfl⟩

private theorem admission_supply {a f hint w v}
    (ok : (admit a f hint).run w = .ok ((),v)) (d : AssetDefId) :
    v.ledger.supply d + burnedBy d ((admit a f hint).trace w) = w.ledger.supply d := by
  have frame := (admit_within transferClass rfl rfl rfl rfl rfl a f hint).trace_allows w
  have keep : ∀ e ∈ (admit a f hint).trace w, e.retires d = false := by
    intro e member
    have := frame e member
    cases e <;> simp_all [transferClass,Effects.allows,LedgerEvent.retires]
  have noMint (es : List LedgerEvent) (safe : ∀ e ∈ es, transferClass.allows e = true) :
      mintedBy d es = 0 := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      have current := safe e List.mem_cons_self
      have rest := ih fun x hx => safe x (List.mem_cons_of_mem e hx)
      change e.minted d + mintedBy d es = 0
      rw [rest]
      cases e <;> simp_all [transferClass,Effects.allows,LedgerEvent.minted]
  simpa only [noMint _ frame,Nat.add_zero] using run_supply ok d keep

variable {c : Terms} {x : States}

private theorem tail (h : Success c x) :
    Batch x.minted.ledger (tailEvents c x) x.final.ledger ∧
    (∀ d, x.final.ledger.supply d + burnedBy d (tailEvents c x) = x.minted.ledger.supply d) ∧
    ∃ rows : List Window, rows.map Window.operation = moves c ∧
      ∀ k, ∃ cs extra, Lines k x.minted.ledger (tailEvents c x) x.final.ledger cs extra rows := by
  have finish := h.finish
  by_cases pos : 0 < c.surplus
  · rw [if_pos pos] at finish
    rw [tailEvents,if_pos pos]
    refine ⟨by simpa only [Terms.send, List.append_nil] using
      Batch.cons (.send ..) finish (.empty _), Transfer.conservation _ _ _ _ _ _ finish, ?_⟩
    obtain ⟨_,p,prepared,call,_,prep,hash,wrapped⟩ := (Transfer.ok ..).mp finish
    obtain ⟨flushed,reserved,occ,z,flush,reserve,body,out⟩ := wrapped
    obtain ⟨r,n,b,y,record,src,dst,pay,persist⟩ := applyPlan_window body
    have policy : x.minted.fam.routing.restricted c.token.id = false := by
      rw [mint_routing h.mint,h.policy,h.unpartitioned]
    obtain ⟨source,dest,amount⟩ := plan_keys policy prep
    have eq : p.source = c.source := source
    have target : p.destination = c.destination := dest
    have diff : p.source ≠ p.destination := by
      rw [eq,target]
      exact fun e => h.separate (congrArg AssetKey.account e)
    let row : Window := ⟨x.minted,b,y,x.final,c.actor,c.source,
      .move p.source p.destination c.surplus⟩
    have valid : row.Valid := by
      constructor
      · intro k
        have balance := (principal_conservation pay).2 k
        have funded := Principal.principal_funded pay
        rw [amount] at balance funded
        by_cases atSrc : k = p.source
        · subst k
          simp [row,debit,credit,balance,diff,Nat.sub_add_cancel funded]
        by_cases atDst : k = p.destination
        · subst k
          simp [row,debit,credit,balance,diff,Ne.symm diff]
        · simp [row,debit,credit,balance,diff,atSrc,atDst]
      obtain ⟨checked,route,auth⟩ := Transfer.authority _ _ _ _ _ _ finish
      have key : checked = c.source := globalKey policy route
      exact ⟨Nat.ne_of_gt pos,by rw [eq],by rw [eq],checked,route,auth,fun _ => key.trans eq.symm⟩
    refine ⟨[row],by simp [row,moves,pos,eq,target],?_⟩
    intro k
    have lines := Lines.send (k := k) finish prep hash ⟨flushed,reserved,occ,flush,reserve,rfl⟩
      record src dst pay persist (by rw [out]) valid (.empty _)
    rw [List.append_nil] at lines
    exact ⟨_,_,lines⟩
  · rw [if_neg pos] at finish
    rw [tailEvents,if_neg pos,finish]
    exact ⟨.empty _,fun _ => rfl,[],by simp [moves,pos],fun _ => ⟨_,_,.empty _⟩⟩

private theorem account {rows : List Window} (h : Success c x)
    (shape : rows.map Window.operation = .mint c.source c.initial :: moves c)
    (st : Statement x.start.ledger x.final.ledger rows) (k : AssetKey) :
    x.final.ledger.amount k + (rows.map (otherLoss [k])).sum =
      x.start.ledger.amount k + (rows.map (otherGain [k])).sum + allocation c k := by
  have b := st.balance [k]
  have cap := h.inventory
  have sep : c.source ≠ c.destination := fun e => h.separate (congrArg AssetKey.account e)
  have rest : c.claims + c.seed + c.surplus = c.initial := by
    unfold Terms.surplus
    omega
  obtain ⟨mint,tail,rfl,minted,moved⟩ := List.map_eq_cons_iff.mp shape
  unfold moves at moved
  by_cases pos : 0 < c.surplus
  · rw [if_pos pos] at moved
    obtain ⟨send,_,rfl,paidOut,empty⟩ := List.map_eq_cons_iff.mp moved
    rw [List.map_eq_nil_iff.mp empty] at b ⊢
    simp only [holdings,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      paid,received,outgoing,incoming,postings,minted,paidOut,debit,credit,allocation] at b ⊢
    by_cases src : k = c.source <;> by_cases dst : k = c.destination <;>
      simp only [src,dst,sep,Ne.symm sep,↓reduceIte] at b ⊢ <;> omega
  · rw [if_neg pos] at moved
    rw [List.map_eq_nil_iff.mp moved] at b ⊢
    simp only [holdings,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      paid,received,outgoing,incoming,postings,minted,debit,credit,allocation] at b ⊢
    by_cases src : k = c.source <;> by_cases dst : k = c.destination <;>
      simp only [src,dst,sep,Ne.symm sep,↓reduceIte] at b ⊢ <;> omega

/-- An invoice for the same ordered calls and trace, indexed by every
    ledger key. Registration has no principal row. Losses and gains are
    measured in the handlers' actual non-principal windows. -/
structure Receipt (c : Terms) (x : States) (rows : List Window) : Prop where
  batch : Batch x.start.ledger (events c x) x.final.ledger
  owner : c.token.domain.bind x.start.fam.domains = some c.actor
  fresh : x.start.ledger.spec c.token.id = none
  balancesFixed : x.registered.ledger.bal = x.start.ledger.bal
  supplyFixed : x.registered.ledger.supply = x.start.ledger.supply
  installed : Installed x.final.ledger c.token
  positive : c.initial ≠ 0
  shape : rows.map Window.operation = .mint c.source c.initial :: moves c
  lines : ∀ k, ∃ cs extra, Lines k x.start.ledger (events c x) x.final.ledger cs extra rows
  supply : ∀ d, x.final.ledger.supply d + burns c x d =
    x.start.ledger.supply d + if d = c.token.id then c.initial else 0
  balance : ∀ k, x.final.ledger.amount k + (rows.map (otherLoss [k])).sum =
    x.start.ledger.amount k + (rows.map (otherGain [k])).sum + allocation c k

/-- The successful register, fixed initial mint and optional treasury
    movement have exactly the issue principal. This also covers equality
    of inventory and supply, when the transfer handler is never invoked. -/
theorem issuance (h : Success c x) : ∃ rows, Receipt c x rows := by
  obtain ⟨later,fees,tailRows,moved,tailLines⟩ := tail h
  have suffix := Batch.cons (.mint ..) h.mint later
  rw [h.handoff] at suffix
  obtain ⟨owner,fresh,bal,supply,present⟩ := registered_once h.register h.live suffix
  obtain ⟨auth,pos,r,m,n,pair,b,pre,adm,token,ready,settled,_,_,route,_,issued,other,balance⟩ :=
    mint_target h.mint
  have key : pair.1 = c.source := globalKey (h.policy.trans h.unpartitioned) route
  let row : Window := ⟨x.entry,b,x.minted,x.minted,c.actor,c.source,.mint pair.1 c.initial⟩
  have valid : row.Valid := by
    refine ⟨?_,pos,auth,route⟩
    intro k
    by_cases same : k = pair.1 <;> simp [row,balance,debit,credit,same]
  have shape : (row :: tailRows).map Window.operation =
      .mint c.source c.initial :: moves c := by simp only [List.map_cons,row,key,moved]
  have lines (k) : ∃ cs extra, Lines k x.start.ledger (events c x) x.final.ledger
      cs extra (row :: tailRows) := by
    obtain ⟨_,_,rest⟩ := tailLines k
    have built := Lines.mint h.mint pre adm token ready settled valid rest
    rw [h.handoff] at built
    exact ⟨_,_,.register h.register built⟩
  obtain ⟨_,_,bill⟩ := lines c.source
  refine ⟨_,.mk (.cons (.register ..) h.register suffix) owner fresh bal supply present
    pos shape lines ?_ (account h shape (statement bill))⟩
  intro d
  have same : n.ledger = m.ledger := by
    obtain ⟨_,_,eq⟩ := mutate_ok.mp token
    rw [eq]
  have settledSupply := (settle_within Effects.transfers rfl rfl _).supply_eq rfl rfl rfl settled
  have costs : m.ledger.supply d + burnedBy d (c.receiveMint.trace x.entry) =
      x.entry.ledger.supply d := admission_supply adm d
  rw [h.handoff,supply] at costs
  have before : b.ledger.supply d + burnedBy d (c.receiveMint.trace x.entry) =
      x.start.ledger.supply d := by rw [settledSupply,same]; exact costs
  have after := fees d
  unfold burns
  split
  · next eq =>
    subst d
    change x.minted.ledger.supply c.token.id = b.ledger.supply c.token.id + c.initial at issued
    omega
  · next ne =>
    have untouched := other d ne
    omega

/-- Exact criterion for reading the principal-only deltas as final
    ledger deltas. It applies independently to each definition and key,
    including third parties and other scopes of the same account. -/
theorem principal_iff {rows} (receipt : Receipt c x rows) (d : AssetDefId) (k : AssetKey) :
    (x.final.ledger.supply d =
      x.start.ledger.supply d + (if d = c.token.id then c.initial else 0) ↔
      burns c x d = 0) ∧
    (x.final.ledger.amount k = x.start.ledger.amount k + allocation c k ↔
      (rows.map (otherLoss [k])).sum = (rows.map (otherGain [k])).sum) := by
  have supply := receipt.supply d
  have balance := receipt.balance k
  constructor <;> omega

/-- No successful non-issuing fee or settlement trace can credit a
    previously empty definition. A transfer or relocation to the key
    would require a funded source of that same definition. -/
private theorem still_empty {d : AssetDefId} {es : List LedgerEvent} {l v : Ledger}
    (ok : replay es l = .ok v) (frame : ∀ e ∈ es, transferClass.allows e = true)
    (empty : ∀ k : AssetKey, k.definition = d → l.amount k = 0) :
    ∀ k : AssetKey, k.definition = d → v.amount k = 0 := by
  induction es generalizing l with
  | nil => cases ok; exact empty
  | cons e es ih =>
    obtain ⟨m,event,rest⟩ := replay_cons_ok ok
    refine ih rest (fun a mem => frame a (List.mem_cons_of_mem _ mem)) ?_
    intro k key
    have allowed := frame e List.mem_cons_self
    have keep : e.retires k.definition = false := by
      cases e <;> simp_all [LedgerEvent.retires,transferClass,Effects.allows]
    have step := (exact_event k event keep).2
    suffices credit l k e = 0 by rw [this,empty k key] at step; omega
    cases e with
    | move s t q =>
      obtain ⟨same,funded,_⟩ := Ledger.move_ok event
      by_cases dst : k = t
      · subst k
        rw [empty s (same.trans key)] at funded
        simp [credit,Nat.eq_zero_of_le_zero funded]
      · simp [credit,dst]
    | relocate s t =>
      have same := (Ledger.relocate_ok event).1
      by_cases dst : k = t
      · subst k
        simp [credit,empty s (same.trans key)]
      · simp [credit,dst]
    | mint => contradiction
    | _ => rfl

/-- On a well-scaled opening ledger the new token has no units to pay
    admission charges with. The entire initial supply appears at the
    factory before any treasury call. Only the optional call can burn
    units of the new definition. -/
theorem fresh_mint (h : Success c x) (scaled : Scaled x.start.ledger) :
    x.registered.ledger.supply c.token.id = 0 ∧
    (∀ k : AssetKey, k.definition = c.token.id → x.registered.ledger.amount k = 0) ∧
    x.minted.ledger.supply c.token.id = c.initial ∧
    (∀ k : AssetKey, k.definition = c.token.id →
      x.minted.ledger.amount k = if k = c.source then c.initial else 0) ∧
    x.final.ledger.supply c.token.id + burnedBy c.token.id (tailEvents c x) = c.initial := by
  obtain ⟨_,receipt⟩ := issuance h
  have supply : x.registered.ledger.supply c.token.id = 0 := by
    rw [receipt.supplyFixed]
    simpa only [receipt.fresh,Precise] using scaled.supply c.token.id
  have empty (k : AssetKey) (key : k.definition = c.token.id) :
      x.registered.ledger.amount k = 0 := by
    simp only [Ledger.amount,receipt.balancesFixed]
    simpa only [key,receipt.fresh,Precise,Ledger.amount] using scaled.balance k
  obtain ⟨_,_,_,m,n,pair,b,_,adm,token,_,settled,_,_,route,_,issued,_,balance⟩ := mint_target h.mint
  have chosen : pair.1 = c.source := globalKey (h.policy.trans h.unpartitioned) route
  have pre : x.entry.ledger.supply c.token.id = 0 := by rw [h.handoff,supply]
  have cost := admission_supply adm c.token.id
  have zero : m.ledger.supply c.token.id = 0 := by omega
  have same : n.ledger = m.ledger := by
    obtain ⟨_,_,eq⟩ := mutate_ok.mp token
    rw [eq]
  have settledSupply := (settle_within Effects.transfers rfl rfl _).supply_eq rfl rfl rfl settled
  have full : x.minted.ledger.supply c.token.id = c.initial := by
    rw [settledSupply,same] at issued
    exact issued.trans (by rw [show m.ledger.supply c.source.definition = 0 from zero,Nat.zero_add])
  refine ⟨supply,empty,full,?_,((tail h).2.1 _).trans full⟩
  have admitted := still_empty (d := c.token.id) (run_replay adm)
    ((admit_within transferClass rfl rfl rfl rfl rfl _ _ _).trace_allows _)
    (by rw [h.handoff]; exact empty)
  have unused := still_empty (d := c.token.id) (run_replay settled)
    ((settle_within transferClass rfl rfl _).trace_allows _) (by rw [same]; exact admitted)
  intro k key
  rw [balance,chosen,unused k key,Nat.zero_add]

/-- The zero-surplus branch has no later settlement at all. -/
theorem no_surplus (h : Success c x) (scaled : Scaled x.start.ledger)
    (equal : c.claims + c.seed = c.initial) :
    tailEvents c x = [] ∧ x.final.ledger.supply c.token.id = c.initial ∧
    ∀ k : AssetKey, k.definition = c.token.id →
      x.final.ledger.amount k = if k = c.source then c.initial else 0 := by
  have zero : ¬ 0 < c.surplus := by unfold Terms.surplus; omega
  have finish := h.finish
  rw [if_neg zero] at finish
  obtain ⟨_,_,full,balances,_⟩ := fresh_mint h scaled
  rw [tailEvents,if_neg zero,finish]
  exact ⟨rfl,full,balances⟩

/-- The registry and numeric families are separate models. If the live
    post-admission mint cache reflects one remaining use, this very mint
    consumes it and the resulting token state refuses another use. -/
theorem one_shot (h : Success c x) :
    ∃ m n, c.receiveMint.run x.entry = .ok ((),m) ∧
      (useMintability c.token.id).run m = .ok ((),n) ∧
      (MintCache.Coherent m.fam → remaining (m.fam.mintability c.token.id) = some 1 →
        remaining (n.fam.mintability c.token.id) = some 0 ∧
        ∀ next, (useMintability c.token.id).run n ≠ .ok ((),next)) := by
  obtain ⟨_,_,_,m,n,_,_,_,adm,token,_⟩ := mint_target h.mint
  exact ⟨m,n,adm,token,last_mint token⟩

end Launchpad

end SoraSwap.Native

open Lean in
run_elab do
  for name in #[`SoraSwap.Native.Launchpad.issuance, `SoraSwap.Native.Launchpad.principal_iff,
      `SoraSwap.Native.Launchpad.fresh_mint, `SoraSwap.Native.Launchpad.no_surplus,
      `SoraSwap.Native.Launchpad.one_shot,
      `SoraSwap.Native.Principal.portfolio, `SoraSwap.Native.Principal.privilege, `SoraSwap.Native.Principal.loss_requires_privilege,
      `SoraSwap.Native.Principal.user_principal, `SoraSwap.Native.precision_at_prefix, `SoraSwap.Native.registered_once, `SoraSwap.Native.native_accounting, `SoraSwap.Native.transfer_authorized,
      `SoraSwap.Native.outgoing_principal, `SoraSwap.Native.group_accounting, `SoraSwap.Native.loss_witness,
      `SoraSwap.Native.admission_routing, `SoraSwap.Native.mint_cache_routing,
      `SoraSwap.Native.hint_consistent, `SoraSwap.Native.resolve_again,
      `SoraSwap.Native.explicit_scope, `SoraSwap.Native.transfer_target,
      `SoraSwap.Native.space_registered_once, `SoraSwap.Native.mint_target, `SoraSwap.Native.burn_target,
      `SoraSwap.Native.mint_authorized, `SoraSwap.Native.burn_authorized, `SoraSwap.Native.last_mint,
      `SoraSwap.Native.scale_floor, `SoraSwap.Native.precision_guard, `SoraSwap.Native.precision_required,
      `SoraSwap.Native.canonical_funding_amount, `SoraSwap.Native.exact_rate, `SoraSwap.Native.signed_conversion,
      `SoraSwap.Native.whole_in_range, `SoraSwap.Native.top_up_exact] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked native ledger accounting against Iroha handler models"
