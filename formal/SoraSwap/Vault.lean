import SoraSwap.Ledger

/-!
One registered vault in `contracts/vaults/manager.ko`. The numbers of accounts
and request names are arbitrary. Requests at other vaults can only reduce the
available name space. Quantities are nonnegative units of 10⁻²⁸. Assume
representable arithmetic, successful asset-definition lookups, distinct asset
IDs, a fresh share asset, stable scales, authenticated callers, checked host
permissions and atomic effects as in Ledger. The transition relation describes
successful calls and allows ordinary share transfers between calls. Assume no
outside share issuance, destruction or withdrawal of allocated custody funds.

The trigger's effect on each scanned, mature open request is modeled separately.
No progress or schedule fairness is assumed. Heights never decrease. A request
whose owner is custody can arise through an external share transfer. Its payment
is a ledger self-transfer, so the custody invariant permits surplus. This also
allows the initial balance of 40 in the Kotodama regression fixture.
-/

namespace SoraSwap.Vault

variable {n m : Nat}

structure Config (n : Nat) where
  underlying : Ledger.Asset
  share : Ledger.Asset
  distinct : underlying ≠ share
  custody : Fin n
  owner : Fin n
  asynchronous : Bool
  scale : Fin 29

def quantum (c : Config n) : Nat := 10 ^ (28 - c.scale.val)

structure Request (n : Nat) where
  owner : Fin n
  amount : Nat
  due : Nat

inductive Status where
  | waiting | ready | paid
  deriving DecidableEq

structure State (n m : Nat) where
  ledger : Ledger.State n
  assets : Nat
  shares : Nat
  pending : Nat
  slot : Nat
  delay : Nat
  request : Fin m → Option (Request n)
  status : Fin m → Status

def initial (c : Config n) (l : Ledger.State n) (slot : Nat) : State n m :=
  ⟨l, 0, 0, 0, slot, if c.asynchronous then 1 else 0, fun _ => none, fun _ => .waiting⟩

def owed (s : State n m) (id : Fin m) : Nat :=
  if s.status id = .paid then 0 else
    match s.request id with
    | none => 0
    | some r => r.amount

def obligations (s : State n m) := ((List.finRange m).map (owed s)).sum

structure Sound (c : Config n) (s : State n m) : Prop where
  ledger : Ledger.Backed s.ledger
  oneToOne : s.assets = s.shares
  supply : s.ledger.supply c.share = s.shares
  custody : s.assets + s.pending ≤ s.ledger.balance c.underlying c.custody
  pending : s.pending = obligations s
  delay : if c.asynchronous then 1 ≤ s.delay ∧ s.delay ≤ 1000000 else s.delay = 0
  terms : ∀ i r, s.request i = some r →
    0 < r.amount ∧ r.amount % quantum c = 0 ∧ (s.status i = .ready → r.due ≤ s.slot)

inductive Event (n m : Nat) where
  | deposit (caller : Fin n) (amount : Nat)
  | request (caller : Fin n) (id : Fin m) (amount : Nat)
  | claim (caller : Fin n) (id : Fin m) (amount : Nat)
  | tick (id : Fin m)
  | setDelay (caller : Fin n) (slots : Nat)
  | advance (slot : Nat)
  | transferShares (src dst : Fin n) (amount : Nat)

private def put {α : Type} (f : Fin m → α) (id : Fin m) (v : α) :=
  fun j => if j = id then v else f j

/-- Events record the successful ledger effects. In particular the owner
    requesting redemption must actually be able to burn the share tokens. -/
inductive Step (c : Config n) (auth : Ledger.Admit n) :
    State n m → Event n m → State n m → Prop where
  | deposit (s : State n m) (a : Fin n) (q : Nat) (mid out : Ledger.State n)
      (positive : 0 < q) (different : a ≠ c.custody)
      (paid : Ledger.step auth s.ledger ⟨c.underlying, .transfer a c.custody q⟩ = some mid)
      (minted : Ledger.step auth mid ⟨c.share, .mint a q⟩ = some out) :
      Step c auth s (.deposit a q)
        { s with ledger := out, assets := s.assets + q, shares := s.shares + q }
  | request (s : State n m) (a : Fin n) (id : Fin m) (q : Nat) (out : Ledger.State n)
      (fresh : s.request id = none) (positive : 0 < q) (enough : q ≤ s.shares)
      (payable : q % quantum c = 0)
      (burned : Ledger.step auth s.ledger ⟨c.share, .burn a q⟩ = some out) :
      Step c auth s (.request a id q)
        { s with
          ledger := out
          assets := s.assets - q
          shares := s.shares - q
          pending := s.pending + q
          status := put s.status id .waiting
          request := put s.request id (some ⟨a, q, s.slot + s.delay⟩) }
  | claim (s : State n m) (a : Fin n) (id : Fin m) (r : Request n) (out : Ledger.State n)
      (found : s.request id = some r) (owner : r.owner = a)
      (mature : (s.status id = .waiting ∧ r.due ≤ s.slot) ∨ s.status id = .ready)
      (paid : Ledger.step auth s.ledger ⟨c.underlying, .transfer c.custody a r.amount⟩ = some out) :
      Step c auth s (.claim a id r.amount)
        { s with ledger := out, pending := s.pending - r.amount, status := put s.status id .paid }
  | tick (s : State n m) (id : Fin m) (r : Request n) (found : s.request id = some r)
      (waiting : s.status id = .waiting) (mature : r.due ≤ s.slot) :
      Step c auth s (.tick id) { s with status := put s.status id .ready }
  | setDelay (s : State n m) (a : Fin n) (slots : Nat)
      (owner : a = c.owner) (asyncMode : c.asynchronous) (bounds : 1 ≤ slots ∧ slots ≤ 1000000) :
      Step c auth s (.setDelay a slots) { s with delay := slots }
  | advance (s : State n m) (slot : Nat) (monotone : s.slot ≤ slot) :
      Step c auth s (.advance slot) { s with slot }
  | transferShares (s : State n m) (src dst : Fin n) (q : Nat) (out : Ledger.State n)
      (moved : Ledger.step auth s.ledger ⟨c.share, .transfer src dst q⟩ = some out) :
      Step c auth s (.transferShares src dst q) { s with ledger := out }

variable {c : Config n} {auth : Ledger.Admit n} {s t u v : State n m} {e : Event n m}

theorem initial_sound {l : Ledger.State n} (backed : Ledger.Backed l)
    (fresh : l.supply c.share = 0) (slot : Nat) :
    Sound c (initial (m := m) c l slot) := by
  have zeros (xs : List (Fin m)) : (xs.map fun _ => (0 : Nat)).sum = 0 := by
    induction xs <;> simp_all
  cases h : c.asynchronous <;>
    constructor <;> simp [initial, backed, fresh, obligations, h]
  all_goals exact (zeros _).symm

/-- The pending counter coincides with all unpaid requests, even after ticks. -/
private theorem pending_step (hs : Sound c s) (h : Step c auth s e t) :
    t.pending = obligations t := by
  have change (id : Fin m) (other : ∀ j, j ≠ id → owed s j = owed t j) :
      s.pending + owed t id = obligations t + owed s id := by
    rw [hs.pending]
    exact Ledger.sum_change _ _ id other _ (List.nodup_finRange m) (List.mem_finRange id)
  cases h with
  | request _ id _ _ fresh _ _ _ _ =>
    have eq := change id (by intro j hj; simp [owed, put, hj])
    simp [owed, put, fresh] at eq
    exact eq
  | claim _ id _ _ found _ mature _ =>
    have eq := change id (by intro j hj; simp [owed, put, hj])
    have unpaid : s.status id ≠ .paid := by grind
    simp [owed, put, found, unpaid] at eq
    exact Nat.sub_eq_of_eq_add eq
  | tick id _ found waiting _ =>
    have eq := change id (by intro j hj; simp [owed, put, hj])
    simp [owed, put, waiting, found] at eq
    exact eq
  | _ => exact hs.pending

private theorem terms_step (hs : Sound c s) (h : Step c auth s e t) :
    ∀ i r, t.request i = some r →
      0 < r.amount ∧ r.amount % quantum c = 0 ∧ (t.status i = .ready → r.due ≤ t.slot) := by
  intro i r hr
  cases h with
  | request _ id _ _ _ positive _ payable _ =>
    by_cases hi : i = id
    · simp [put, hi] at hr
      subst r
      simp [put, hi, positive, payable]
    · simp [put, hi] at hr ⊢
      exact hs.terms i r hr
  | claim _ id _ _ _ _ _ _ =>
    obtain ⟨pos, payable, ready⟩ := hs.terms i r hr
    refine ⟨pos, payable, ?_⟩
    by_cases hi : i = id
    · simp [put, hi]
    · simpa [put, hi] using ready
  | tick id _ found _ mature =>
    obtain ⟨pos, payable, ready⟩ := hs.terms i r hr
    refine ⟨pos, payable, ?_⟩
    by_cases hi : i = id
    · subst i
      have eq := Option.some.inj (found.symm.trans hr)
      subst r
      exact fun _ => mature
    · simpa [put, hi] using ready
  | advance _ mono =>
    obtain ⟨pos, payable, ready⟩ := hs.terms i r hr
    exact ⟨pos, payable, fun h => Nat.le_trans (ready h) mono⟩
  | _ => exact hs.terms i r hr

theorem unpaid_funded (hs : Sound c s) {id : Fin m} {r : Request n}
    (found : s.request id = some r) (unpaid : s.status id ≠ .paid) :
    r.amount ≤ s.pending := by
  have le (xs : List (Fin m)) (mem : id ∈ xs) : owed s id ≤ (xs.map (owed s)).sum := by
    induction xs with
    | nil => simp at mem
    | cons j xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp mem with h | h
      · subst j; omega
      · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)
  rw [hs.pending]
  have h : owed s id = r.amount := by simp [owed, found, unpaid]
  rw [← h]
  exact le _ (List.mem_finRange _)

theorem preserves (hs : Sound c s) (h : Step c auth s e t) : Sound c t := by
  have total := pending_step hs h
  have terms := terms_step hs h
  have balanced := hs.oneToOne
  have supply := hs.supply
  have custody := hs.custody
  cases h with
  | deposit a q mid out _ different paid minted =>
    have hmid := Ledger.preserves paid hs.ledger
    have gain := ((Ledger.exact_step paid).2.1 c.custody).2
    simp [Ledger.debit, Ledger.credit, Ne.symm different] at gain
    have issue := (Ledger.exact_step minted).2.2
    simp [Ledger.issued, Ledger.destroyed] at issue
    have same := (Ledger.frame paid c.share c.distinct.symm).2.1
    have unchanged := (Ledger.frame minted c.underlying c.distinct).2.2
    refine ⟨Ledger.preserves minted hmid, ?_, ?_, ?_, total, hs.delay, terms⟩
    · exact congrArg (· + q) balanced
    · show out.supply c.share = s.shares + q
      rw [issue, same, supply]
    · show s.assets + q + s.pending ≤ out.balance c.underlying c.custody
      rw [unchanged, gain]
      omega
  | request _ _ q out _ _ _ _ burned =>
    have burn := (Ledger.exact_step burned).2.2
    simp [Ledger.issued, Ledger.destroyed] at burn
    have same := (Ledger.frame burned c.underlying c.distinct).2.2
    refine ⟨Ledger.preserves burned hs.ledger, ?_, ?_, ?_, total, hs.delay, terms⟩
    · exact congrArg (· - q) balanced
    · show out.supply c.share = s.shares - q
      omega
    · show s.assets - q + (s.pending + q) ≤ out.balance c.underlying c.custody
      rw [same]
      omega
  | claim a _ r out found _ mature paid =>
    have bound := unpaid_funded hs found (by grind)
    have loss := ((Ledger.exact_step paid).2.1 c.custody).2
    simp [Ledger.debit, Ledger.credit] at loss
    refine ⟨Ledger.preserves paid hs.ledger, balanced, ?_, ?_, total, hs.delay, terms⟩
    · exact ((Ledger.frame paid c.share c.distinct.symm).2.1).trans supply
    · show s.assets + (s.pending - r.amount) ≤ out.balance c.underlying c.custody
      omega
  | transferShares _ _ _ _ moved =>
    have same := (Ledger.exact_step moved).2.2
    simp [Ledger.destroyed, Ledger.issued] at same
    refine ⟨Ledger.preserves moved hs.ledger, balanced, same.trans supply, ?_, total, hs.delay, terms⟩
    exact (Ledger.frame moved c.underlying c.distinct).2.2.symm ▸ custody
  | setDelay _ _ _ asyncMode bounds =>
    refine ⟨hs.ledger, balanced, supply, custody, total, ?_, terms⟩
    simpa [asyncMode] using bounds
  | _ => exact ⟨hs.ledger, balanced, supply, custody, total, hs.delay, terms⟩

variable {a b : Fin n} {id : Fin m} {q p : Nat}

theorem deposit_exact (h : Step c auth s (.deposit a q) t) :
    0 < q ∧ a ≠ c.custody ∧
    t.ledger.balance c.underlying a + q = s.ledger.balance c.underlying a ∧
    t.ledger.balance c.underlying c.custody = s.ledger.balance c.underlying c.custody + q ∧
    t.ledger.balance c.share a = s.ledger.balance c.share a + q ∧
    t.assets = s.assets + q ∧ t.shares = s.shares + q ∧ t.pending = s.pending := by
  cases h with
  | deposit _ _ mid out pos diff paid minted =>
    have loss := ((Ledger.exact_step paid).2.1 a).2
    have gain := ((Ledger.exact_step paid).2.1 c.custody).2
    have mint := ((Ledger.exact_step minted).2.1 a).2
    simp [Ledger.debit, Ledger.credit, diff, Ne.symm diff] at loss gain mint
    have backing := (Ledger.frame minted c.underlying c.distinct).2.2
    have original := (Ledger.frame paid c.share c.distinct.symm).2.2
    exact ⟨pos, diff, by simpa [backing] using loss, by simpa [backing] using gain,
      by simpa [original] using mint, rfl, rfl, rfl⟩

theorem request_exact (hs : Sound c s) (h : Step c auth s (.request a id q) t) :
    s.request id = none ∧ 0 < q ∧ q % quantum c = 0 ∧
    t.request id = some ⟨a, q, s.slot + s.delay⟩ ∧ t.status id = .waiting ∧
    t.ledger.balance c.share a + q = s.ledger.balance c.share a ∧
    t.ledger.balance c.underlying = s.ledger.balance c.underlying ∧
    t.assets + q = s.assets ∧ t.shares + q = s.shares ∧ t.pending = s.pending + q := by
  cases h with
  | request _ _ _ out fresh pos enough payable burned =>
    have burn := ((Ledger.exact_step burned).2.1 a).2
    simp [Ledger.debit, Ledger.credit] at burn
    exact ⟨fresh, pos, payable, by simp [put], by simp [put], burn,
      (Ledger.frame burned c.underlying c.distinct).2.2,
      Nat.sub_add_cancel (hs.oneToOne.symm ▸ enough), Nat.sub_add_cancel enough, rfl⟩

/-- The waiting and trigger-ready paths both enforce the original maturity.
    Receipt of underlying is exact for a distinct caller. -/
theorem claim_exact (hs : Sound c s) (h : Step c auth s (.claim a id q) t) :
    (∃ due ≤ s.slot, s.request id = some ⟨a, q, due⟩) ∧
    0 < q ∧ q % quantum c = 0 ∧ t.status id = .paid ∧
    t.pending + q = s.pending ∧ t.assets = s.assets ∧ t.shares = s.shares ∧
    t.ledger.supply = s.ledger.supply ∧
    (a ≠ c.custody →
      t.ledger.balance c.underlying a = s.ledger.balance c.underlying a + q ∧
      t.ledger.balance c.underlying c.custody + q = s.ledger.balance c.underlying c.custody) ∧
    (a = c.custody → t.ledger.balance c.underlying = s.ledger.balance c.underlying) := by
  cases h with
  | claim _ _ r out found owner mature paid =>
    obtain ⟨pos, payable, ready⟩ := hs.terms id r found
    have due : r.due ≤ s.slot := mature.elim And.right ready
    have bound := unpaid_funded hs found (by grind)
    refine ⟨⟨r.due, due, by rw [← owner]; exact found⟩, pos, payable, by simp [put],
      Nat.sub_add_cancel bound, rfl, rfl, ?_, ?_, ?_⟩
    · funext coin
      by_cases eq : coin = c.underlying
      · subst coin
        simpa [Ledger.destroyed, Ledger.issued] using (Ledger.exact_step paid).2.2
      · exact (Ledger.frame paid coin eq).2.1
    · intro diff
      have gain := ((Ledger.exact_step paid).2.1 a).2
      have loss := ((Ledger.exact_step paid).2.1 c.custody).2
      simp [Ledger.debit, Ledger.credit, diff, Ne.symm diff] at gain loss
      exact ⟨gain, loss⟩
    · intro eq
      rw [eq] at paid
      exact (Ledger.self_transfer paid).1

theorem delay_change (h : Step c auth s (.setDelay a q) t) :
    a = c.owner ∧ c.asynchronous ∧ 1 ≤ q ∧ q ≤ 1000000 ∧ t.delay = q ∧
    t.request = s.request := by
  cases h with
  | setDelay _ _ owner asyncMode bounds => exact ⟨owner, asyncMode, bounds.1, bounds.2, rfl, rfl⟩

/-- Arbitrarily many successful transitions, including interleaved transfers
    of the bearer shares. A failed transaction adds no transition. -/
inductive Run (c : Config n) (auth : Ledger.Admit n) : State n m → State n m → Prop where
  | refl (s : State n m) : Run c auth s s
  | next {s t u : State n m} {e : Event n m} (prior : Run c auth s t) (step : Step c auth t e u) :
      Run c auth s u

theorem run_sound (hs : Sound c s) (h : Run c auth s t) : Sound c t := by
  induction h with
  | refl => exact hs
  | next _ step ih => exact preserves ih step

private theorem kept {r : Request n} (found : s.request id = some r) (h : Step c auth s e t) :
    t.request id = some r ∧ (s.status id = .paid → t.status id = .paid) := by
  cases h with
  | request _ j _ _ fresh _ _ _ _ =>
    have diff : id ≠ j := by grind
    simp [put, diff, found]
  | claim _ j _ _ _ _ _ _ =>
    refine ⟨found, ?_⟩
    by_cases same : id = j <;> simp [put, same]
  | tick j _ _ waiting _ =>
    refine ⟨found, ?_⟩
    by_cases same : id = j <;> simp [put, same, waiting]
  | _ => exact ⟨found, fun h => h⟩

theorem immutable {r : Request n} (found : s.request id = some r) (h : Run c auth s t) :
    t.request id = some r ∧ (s.status id = .paid → t.status id = .paid) := by
  induction h with
  | refl => exact ⟨found, fun h => h⟩
  | next _ step ih =>
    obtain ⟨saved, paid⟩ := kept ih.1 step
    exact ⟨saved, paid ∘ ih.2⟩

theorem request_id_unique (first : Step c auth s (.request a id q) t) (later : Run c auth t u) :
    ¬ Step c auth u (.request b id p) v := by
  have saved : t.request id = some ⟨a, q, s.slot + s.delay⟩ := by
    cases first; simp [put]
  have used := (immutable saved later).1
  intro second
  cases second with
  | request _ _ _ _ fresh _ _ _ _ => simp [fresh] at used

/-- Changing the delay or triggering readiness in between the request and
    payment cannot change the beneficiary, amount or original deadline. -/
theorem redemption_binding (hs : Sound c s) (opened : Step c auth s (.request a id q) t)
    (later : Run c auth t u) (claimed : Step c auth u (.claim b id p) v) :
    b = a ∧ p = q ∧ s.slot + s.delay ≤ u.slot := by
  obtain ⟨_, _, _, recorded, _⟩ := request_exact hs opened
  have keptRequest := (immutable recorded later).1
  have hu := run_sound (preserves hs opened) later
  obtain ⟨due, mature, actual⟩ := (claim_exact hu claimed).1
  have eq := Option.some.inj (actual.symm.trans keptRequest)
  cases eq
  exact ⟨rfl, rfl, mature⟩

theorem no_repeat_claim (first : Step c auth s (.claim a id q) t) (later : Run c auth t u) :
    ¬ Step c auth u (.claim b id p) v := by
  have saved : ∃ r, t.request id = some r ∧ t.status id = .paid := by
    cases first with
    | claim _ _ r _ found _ _ _ => exact ⟨r, found, by simp [put]⟩
  obtain ⟨_, found, paid⟩ := saved
  have closed := (immutable found later).2 paid
  intro second
  cases second with
  | claim _ _ _ _ _ _ mature _ => simp [closed] at mature

def surplus (c : Config n) (s : State n m) :=
  s.ledger.balance c.underlying c.custody - (s.assets + s.pending)

def retained (c : Config n) : Event n m → Nat
  | .claim who _ amount => if who = c.custody then amount else 0
  | _ => 0

/-- A self-claim retires a liability without moving funds. Every other
    transition preserves the custody surplus exactly. -/
theorem custody_delta (hs : Sound c s) (h : Step c auth s e t) :
    surplus c t = surplus c s + retained c e := by
  have solvent := hs.custody
  unfold surplus
  cases e with
  | deposit a q =>
    obtain ⟨_, _, _, gain, _, assets, _, pending⟩ := deposit_exact h
    simp only [retained]
    omega
  | request a id q =>
    obtain ⟨_, _, _, _, _, _, same, assets, _, pending⟩ := request_exact hs h
    rw [same]
    simp only [retained]
    omega
  | claim a id q =>
    obtain ⟨_, _, _, _, pending, assets, _, _, moved, self⟩ := claim_exact hs h
    by_cases eq : a = c.custody
    · rw [self eq]
      simp only [retained, eq, ite_true]
      omega
    · have loss := (moved eq).2
      simp only [retained, eq, ite_false]
      omega
  | transferShares src dst q =>
    cases h with
    | transferShares _ _ _ _ moved =>
      simp [retained, (Ledger.frame moved c.underlying c.distinct).2.2]
  | _ => cases h; rfl

/-- Construct a full deposit, request and claim at the first eligible slot
    whenever the four ledger operations succeed. All balances and supplies
    return to their original values. The request ID remains consumed. -/
theorem round_trip (hs : Sound c s) (fresh : s.request id = none)
    (diff : a ≠ c.custody) (pos : 0 < q) (payable : q % quantum c = 0)
    {l₁ l₂ l₃ l₄ : Ledger.State n}
    (transfer : Ledger.step auth s.ledger ⟨c.underlying, .transfer a c.custody q⟩ = some l₁)
    (mint : Ledger.step auth l₁ ⟨c.share, .mint a q⟩ = some l₂)
    (burn : Ledger.step auth l₂ ⟨c.share, .burn a q⟩ = some l₃)
    (pay : Ledger.step auth l₃ ⟨c.underlying, .transfer c.custody a q⟩ = some l₄) :
    ∃ d r w t, Step c auth s (.deposit a q) d ∧ Step c auth d (.request a id q) r ∧
      Step c auth r (.advance (s.slot + s.delay)) w ∧ Step c auth w (.claim a id q) t ∧
      Sound c t ∧ t.status id = .paid ∧ t.pending = s.pending ∧
      t.assets = s.assets ∧ t.shares = s.shares ∧
      t.ledger.balance = s.ledger.balance ∧ t.ledger.supply = s.ledger.supply := by
  have dep := Step.deposit (c := c) s a q l₁ l₂ pos diff transfer mint
  let d := { s with ledger := l₂, assets := s.assets + q, shares := s.shares + q }
  have req := Step.request (c := c) d a id q l₃ fresh pos (Nat.le_add_left _ _) payable burn
  let claim : Request n := ⟨a, q, s.slot + s.delay⟩
  let r := { d with
    ledger := l₃
    assets := d.assets - q
    shares := d.shares - q
    pending := d.pending + q
    request := put d.request id (some claim)
    status := put d.status id .waiting }
  let w := { r with slot := claim.due }
  have wait := Step.advance (c := c) (auth := auth) r claim.due (Nat.le_add_right _ _)
  have payment := Step.claim (c := c) w a id claim l₄ (by simp [w, r, put]) rfl
    (.inl ⟨by simp [w, r, put], Nat.le_refl _⟩) pay
  have final := preserves (preserves (preserves (preserves hs dep) req) wait) payment
  have balances : l₄.balance = s.ledger.balance := by
    funext coin i
    by_cases underlying : coin = c.underlying
    · subst coin
      have into := ((Ledger.exact_step transfer).2.1 i).2
      have out := ((Ledger.exact_step pay).2.1 i).2
      rw [(Ledger.frame burn c.underlying c.distinct).2.2,
          (Ledger.frame mint c.underlying c.distinct).2.2] at out
      simp only [Ledger.debit, Ledger.credit] at into out
      omega
    · rw [(Ledger.frame pay coin underlying).2.2]
      by_cases share : coin = c.share
      · subst coin
        have issued := ((Ledger.exact_step mint).2.1 i).2
        have destroyed := ((Ledger.exact_step burn).2.1 i).2
        rw [(Ledger.frame transfer c.share underlying).2.2] at issued
        simp only [Ledger.debit, Ledger.credit] at issued destroyed
        omega
      · rw [(Ledger.frame burn coin share).2.2, (Ledger.frame mint coin share).2.2,
            (Ledger.frame transfer coin underlying).2.2]
  refine ⟨d, r, w, _, dep, req, wait, payment, final, by simp [put], ?_, ?_, ?_, balances, ?_⟩
  · exact Nat.add_sub_cancel _ _
  · exact Nat.add_sub_cancel _ _
  · exact Nat.add_sub_cancel _ _
  · funext asset
    have last : Ledger.Backed l₄ := final.ledger
    show l₄.supply asset = s.ledger.supply asset
    rw [← last asset, balances, hs.ledger asset]

end SoraSwap.Vault
