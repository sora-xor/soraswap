import SoraSwap.Bins

/-!
A single TWAMM order of dlmm_hooks/hook_manager.ko in units of 10⁻²⁸.
Assume a fresh ID, correct 64-slot allocation/release, authenticated roles,
enabled scheduling, immutable distinct pair and custody, matching router and
pool, correct bin inputs, representable arithmetic and atomic transfers.
Refund, reserve and fee totals are ghost accounting fields. Every accepted
router call must fill the entire slice. The separate limit-order recording
path permits partial fills. No scheduler fairness or successful retry is assumed.
-/
namespace SoraSwap.Twamm

structure Order where
  owner : Nat
  total : Nat
  slice : Nat
  minimumOut : Nat
  start : Nat
  interval : Nat
  inputTick : Nat
  outputTick : Nat
  minimumSlice : Nat

structure Scheduled (o : Order) (now maxWait active : Nat) : Prop where
  capacity : active < 64
  wait : maxWait ≤ 1000000
  start : now ≤ o.start ∧ o.start - now ≤ maxWait
  interval : 0 < o.interval ∧ o.interval ≤ maxWait
  sizes : 0 < o.minimumSlice ∧ o.minimumSlice ≤ o.slice ∧ o.slice ≤ o.total
  ticks : 0 < o.inputTick ∧ 0 < o.outputTick
  aligned : o.inputTick ∣ o.total ∧ o.inputTick ∣ o.slice
  tail : o.total % o.slice = 0 ∨ o.minimumSlice ≤ o.total % o.slice

inductive Status where
  | live | finished | cancelled | stale
  deriving DecidableEq

structure State where
  remaining : Nat
  executedIn : Nat
  executedOut : Nat
  claimed : Nat
  nextSlot : Nat
  skips : Nat
  suspect : Bool
  status : Status
  refunded : Nat
  reserves : Nat
  fees : Nat

def initial (o : Order) : State :=
  ⟨o.total, 0, 0, 0, o.start, 0, false, .live, 0, 0, 0⟩

def amount (o : Order) (s : State) := min s.remaining o.slice

def required (o : Order) (s : State) :=
  let proportional := o.minimumOut * amount o s / o.total
  if s.remaining ≤ amount o s then max proportional (o.minimumOut - s.executedOut)
  else proportional

structure Sound (o : Order) (s : State) : Prop where
  principal : s.remaining + s.executedIn + s.refunded = o.total
  split : s.reserves + s.fees = s.executedIn
  aligned : o.inputTick ∣ s.remaining
  proceeds : o.outputTick ∣ s.executedOut
  claims : s.claimed ≤ s.executedOut
  active : s.status = .live →
    0 < s.remaining ∧ s.remaining % o.slice = o.total % o.slice ∧ s.refunded = 0 ∧ s.claimed = 0
  closed : s.status ≠ .live → s.remaining = 0
  minimum : s.status = .finished → o.minimumOut ≤ s.executedOut

variable {o : Order} {s t u : State} {now maxWait active : Nat}

theorem scheduled_sound (h : Scheduled o now maxWait active) : Sound o (initial o) := by
  obtain ⟨small, size, total⟩ := h.sizes
  have pos : 0 < o.total := by omega
  constructor <;> simp [initial, pos, h.aligned.1]

theorem valid_slice (h : Scheduled o now maxWait active) (hs : Sound o s)
    (live : s.status = .live) :
    0 < amount o s ∧ o.minimumSlice ≤ amount o s ∧
    amount o s ≤ s.remaining ∧ o.inputTick ∣ amount o s := by
  obtain ⟨pos, tail, _⟩ := hs.active live
  have lower := h.sizes.1
  by_cases short : s.remaining < o.slice
  · rw [Nat.mod_eq_of_lt short] at tail
    have minTail := h.tail
    rw [amount, Nat.min_eq_left (Nat.le_of_lt short)]
    exact ⟨pos, by omega, Nat.le_refl _, hs.aligned⟩
  · rw [amount, Nat.min_eq_right (Nat.le_of_not_gt short)]
    exact ⟨Nat.lt_of_lt_of_le lower h.sizes.2.1, h.sizes.2.1, Nat.le_of_not_gt short, h.aligned.2⟩

/-- The router checks min_out in output units. The plan's output counts ticks. -/
structure Route (o : Order) (s : State) where
  bins : List Bins.Bin
  input : Nat
  used : Nat
  paid : Nat
  same : ∀ b ∈ bins, b.rate.inputTick = o.inputTick ∧ b.rate.outputTick = o.outputTick
  size : input * o.inputTick = amount o s
  accepted : Bins.settle (Bins.plan bins input) input (Pricing.up (required o s) o.outputTick)
    true = some (used, paid)

def Route.output (r : Route o s) := r.paid * o.outputTick

theorem exact_route (h : Scheduled o now maxWait active) (r : Route o s) :
    let plan := Bins.plan r.bins r.input
    r.used = r.input ∧ plan.reserves + plan.fees = amount o s ∧
    required o s ≤ r.output ∧ 0 < r.output ∧ o.outputTick ∣ r.output := by
  obtain ⟨_, _, full, paid, minimum, delta⟩ :=
    Bins.accepted (fun b hb => (r.same b hb).1) r.accepted
  have all := full rfl
  exact ⟨all, by rw [delta, all, r.size],
    (Pricing.ceil_iff _ _ _ h.ticks.2).mp minimum, Nat.mul_pos paid h.ticks.2, Nat.dvd_mul_left _ _⟩

def fill (o : Order) (s : State) (slot : Nat) (r : Route o s) : State :=
  let left := s.remaining - amount o s
  let plan := Bins.plan r.bins r.input
  { s with
    remaining := left
    executedIn := s.executedIn + amount o s
    executedOut := s.executedOut + r.output
    nextSlot := slot + o.interval
    skips := 0
    suspect := false
    status := if left = 0 then .finished else .live
    reserves := s.reserves + plan.reserves
    fees := s.fees + plan.fees }

theorem fill_sound (h : Scheduled o now maxWait active) (hs : Sound o s)
    (live : s.status = .live) (slot : Nat) (r : Route o s) :
    Sound o (fill o s slot r) := by
  obtain ⟨_, _, le, aligned⟩ := valid_slice h hs live
  obtain ⟨_, split, price, _, output⟩ := exact_route h r
  obtain ⟨_, tail, refund, unclaimed⟩ := hs.active live
  have principal := hs.principal
  have accounted := hs.split
  have claims := hs.claims
  refine ⟨?_, ?_, Nat.dvd_sub hs.aligned aligned, Nat.dvd_add hs.proceeds output, ?_, ?_, ?_, ?_⟩
  · simp only [fill]; omega
  · simp only [fill]; omega
  · simp only [fill]; omega
  · simp only [fill]
    split
    · simp
    · next left =>
      have size : o.slice < s.remaining := by unfold amount at left; omega
      exact fun _ => ⟨Nat.pos_of_ne_zero left, by
        rw [amount, Nat.min_eq_right (Nat.le_of_lt size), ← Nat.mod_eq_sub_mod (Nat.le_of_lt size), tail],
        refund, unclaimed⟩
  · simp only [fill]; split <;> simp_all
  · simp only [fill]
    split
    · next done =>
      have last : s.remaining ≤ amount o s := by omega
      simp [required, last] at price
      omega
    · simp

inductive Event where
  | routed (slot input output : Nat)
  | skipped (due current : Nat)
  | refund (caller recipient amount : Nat) (stale : Bool)
  | claim (caller amount : Nat)

/-- Only ticks handling this order appear. A late tick performs recovery,
    never a fill. A closed venue or an unhandled order adds no transition. -/
inductive Step (o : Order) (s : State) : Event → State → Prop where
  | routed (last cadence slot currentMin quoted : Nat) (r : Route o s)
      (live : s.status = .live) (positive : 0 < cadence)
      (onTime : slot = last + cadence) (due : s.nextSlot ≤ slot)
      (size : currentMin ≤ amount o s) (quote : required o s ≤ quoted) :
      Step o s (.routed slot (amount o s) r.output) (fill o s slot r)
  | skipped (due current currentMin quoted : Nat)
      (live : s.status = .live) (eligible : s.nextSlot ≤ due) (time : due ≤ current)
      (reason : amount o s < currentMin ∨ due < current ∨ quoted < required o s) :
      Step o s (.skipped due current)
        { s with
          skips := s.skips + 1
          suspect := if amount o s < currentMin then s.suspect else decide (due < current) }
  | close (caller limit : Nat) (stale : Bool)
      (live : s.status = .live) (bounds : 0 < limit ∧ limit ≤ 1000000)
      (allowed : if stale then limit < s.skips else caller = o.owner) :
      Step o s (.refund caller o.owner s.remaining stale)
        { s with remaining := 0, refunded := s.refunded + s.remaining,
                 status := if stale then .stale else .cancelled }
  | claim (closed : s.status ≠ .live) (positive : s.claimed < s.executedOut) :
      Step o s (.claim o.owner (s.executedOut - s.claimed)) { s with claimed := s.executedOut }

variable {e : Event}

theorem preserves (scheduled : Scheduled o now maxWait active) (hs : Sound o s)
    (h : Step o s e t) : Sound o t := by
  cases h with
  | routed _ _ slot _ _ r live _ _ _ _ _ => exact fill_sound scheduled hs live slot r
  | skipped =>
    exact ⟨hs.principal, hs.split, hs.aligned, hs.proceeds, hs.claims, hs.active, hs.closed, hs.minimum⟩
  | close _ _ stale _ _ _ =>
    have balance := hs.principal
    refine ⟨by simp only; omega, hs.split, by simp, hs.proceeds, hs.claims, ?_, ?_, ?_⟩ <;>
      cases stale <;> simp
  | claim closed _ =>
    exact ⟨hs.principal, hs.split, hs.aligned, hs.proceeds, Nat.le_refl _,
      fun live => False.elim (closed live), hs.closed, hs.minimum⟩

theorem route_progress {slot input output : Nat} (scheduled : Scheduled o now maxWait active)
    (h : Step o s (.routed slot input output) t) :
    s.nextSlot ≤ slot ∧ t.nextSlot = slot + o.interval ∧ slot < t.nextSlot ∧
    t.skips = 0 ∧ t.suspect = false ∧ input = amount o s ∧
    o.minimumOut * input / o.total ≤ output ∧ required o s ≤ output := by
  cases h with
  | routed _ _ _ _ _ r _ _ _ due _ _ =>
    have price := (exact_route scheduled r).2.2.1
    refine ⟨due, rfl, Nat.lt_add_of_pos_right scheduled.interval.1, rfl, rfl, rfl, ?_, price⟩
    dsimp only [required] at price
    split at price
    · exact Nat.le_trans (Nat.le_max_left _ _) price
    · exact price

theorem refund_exact {caller recipient q : Nat} {stale : Bool}
    (hs : Sound o s) (h : Step o s (.refund caller recipient q stale) t) :
    recipient = o.owner ∧ (stale = false → caller = o.owner) ∧
    (stale → ∃ limit, 0 < limit ∧ limit ≤ 1000000 ∧ limit < s.skips) ∧
    q = s.remaining ∧ t.executedIn + q = o.total ∧ t.executedOut = s.executedOut ∧
    t.remaining = 0 ∧ t.status ≠ .live := by
  cases h with
  | close _ limit _ live bounds allowed =>
    have noRefund := (hs.active live).2.2.1
    have principal := hs.principal
    refine ⟨rfl, ?_, ?_, rfl, by simp only; omega, rfl, rfl, ?_⟩
    · intro off; simpa [off] using allowed
    · intro on; exact ⟨limit, bounds.1, bounds.2, by simpa [on] using allowed⟩
    · cases stale <;> simp

inductive Run (o : Order) : State → State → Prop where
  | refl (s : State) : Run o s s
  | next {s t u : State} {e : Event} (prior : Run o s t) (step : Step o t e u) : Run o s u

theorem accounting (scheduled : Scheduled o now maxWait active) (h : Run o (initial o) s) :
    Sound o s ∧ (s.claimed = 0 ∨ s.claimed = s.executedOut) := by
  induction h with
  | refl => exact ⟨scheduled_sound scheduled, Or.inl rfl⟩
  | next _ step ih =>
    refine ⟨preserves scheduled ih.1 step, ?_⟩
    cases step with
    | routed _ _ _ _ _ _ live _ _ _ _ _ => exact Or.inl (ih.1.active live).2.2.2
    | claim => exact Or.inr rfl
    | _ => exact ih.2

theorem closed_forever (closed : s.status ≠ .live) (later : Run o s t) :
    t.status = s.status ∧ t.executedOut = s.executedOut ∧ t.refunded = s.refunded := by
  induction later with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | next _ step ih =>
    cases step with
    | claim => exact ih
    | _ => grind

/-- A successful claim pays all proceeds to the owner once. Even after
    cancellation or stale removal it leaves no subsequent order transition. -/
theorem single_claim {caller q : Nat} (scheduled : Scheduled o now maxWait active)
    (prior : Run o (initial o) s) (paid : Step o s (.claim caller q) t) :
    caller = o.owner ∧ 0 < q ∧ q = s.executedOut ∧ t.claimed = q ∧
    ∀ event next, ¬ Step o t event next := by
  have all := (accounting scheduled prior).2
  cases paid with
  | claim closed positive =>
    have zero : s.claimed = 0 := all.resolve_right (Nat.ne_of_lt positive)
    refine ⟨rfl, by omega, by omega, by simp [zero], ?_⟩
    intro event next later
    cases later <;> grind

/-- record_execution is a separate administrative accounting path. Its
    cumulative ceiling preserves the limit even on a partial execution. -/
theorem limit_record (total minimum executed paid input output : Nat)
    (positive : 0 < input) (cap : input ≤ total - executed)
    (price : Pricing.up (minimum * (executed + input)) total ≤ paid + output) :
    executed + input ≤ total ∧ minimum * (executed + input) ≤ (paid + output) * total ∧
    (executed + input = total → minimum ≤ paid + output) := by
  have size : 0 < total := by omega
  have bound := (Pricing.ceil_iff _ _ _ size).mp price
  refine ⟨by omega, bound, ?_⟩
  intro done
  rw [done] at bound
  exact Nat.le_of_mul_le_mul_right bound size

end SoraSwap.Twamm
