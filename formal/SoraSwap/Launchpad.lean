import SoraSwap.Pricing
import SoraSwap.Accounting

/-!
Sale factory allocation counters and ring-fenced inventory. Each entry
represents one fresh allocation ID. The two possible settlements are
exclusive. "Refundable" includes a successful but unseeded sale strictly
past its deadline. Assume nondecreasing block height, stable ticks and
correct allocation lookup. Accounts and actual dispatch are external.
-/
namespace SoraSwap.Launchpad

def vested (amount start finish now tick : Nat) : Nat :=
  if now < start then 0 else if now ≥ finish then amount
  else Pricing.down (amount * (now - start)) (finish - start) tick

theorem vesting {amount start finish now tick : Nat}
    (window : start < finish) (positive : 0 < tick) (aligned : tick ∣ amount) :
    vested amount start finish now tick ≤ amount ∧
    tick ∣ vested amount start finish now tick ∧
    (now ≥ finish → vested amount start finish now tick = amount) ∧
    (start ≤ now → now < finish →
      let q := vested amount start finish now tick
      q * (finish - start) ≤ amount * (now - start) ∧
      amount * (now - start) < (q + tick) * (finish - start)) := by
  unfold vested
  split
  · exact ⟨by omega, by simp, by omega, by omega⟩
  split
  · exact ⟨by omega, aligned, by omega, by omega⟩
  have pos := Nat.sub_pos_of_lt window
  have floor := Pricing.floor_spec (amount * (now - start)) (finish - start) tick pos positive
  exact ⟨Pricing.proportional_bound amount (by omega) pos positive, floor.2.2, by omega,
    fun _ _ => ⟨floor.1, floor.2.1⟩⟩

theorem monotone {amount start finish now later tick : Nat}
    (window : start < finish) (ht : 0 < tick) (dv : tick ∣ amount) (le : now ≤ later) :
    vested amount start finish now tick ≤ vested amount start finish later tick := by
  by_cases done : later ≥ finish
  · rw [(vesting window ht dv).2.2.1 done]
    exact (vesting window ht dv).1
  by_cases early : now < start
  · simp [vested, early]
  have earlier : ¬now ≥ finish := by omega
  have late : ¬later < start := by omega
  simp only [vested, early, earlier, done, late, ite_false, Pricing.down]
  exact Nat.mul_le_mul_right tick (Nat.div_le_div_right
    (Nat.mul_le_mul_left amount (Nat.sub_le_sub_right le start)))

structure Allocation where
  paid : Nat
  bought : Nat
  claimed : Nat
  refunded : Nat

abbrev Book := List Allocation

def total (f : Allocation → Nat) (xs : Book) := (xs.map f).sum

inductive Phase where
  | collecting | ready (deadline : Nat) | seeded | refundable
  deriving DecidableEq

structure Sale where
  phase : Phase
  book : Book
  raised : Nat
  sold : Nat
  claimed : Nat
  refunded : Nat
  inventory : Nat
  seed : Nat

def initial (claims seed : Nat) : Sale :=
  ⟨.collecting, [], 0, 0, 0, 0, claims, seed⟩

/-- Cash and stock attributed to this sale in the shared factory vault. -/
def cash (s : Sale) := if s.phase = .seeded then 0 else s.raised - s.refunded
def stock (s : Sale) := s.inventory + s.seed

def reserve (s : Sale) := if s.phase = .seeded then s.sold - s.claimed else 0

structure Valid (hard : Nat) (s : Sale) : Prop where
  received : s.raised = total Allocation.paid s.book
  sold : s.sold = total Allocation.bought s.book
  claimed : s.claimed = total Allocation.claimed s.book
  refunded : s.refunded = total Allocation.refunded s.book
  cap : s.raised ≤ hard
  consistent : ∀ p ∈ s.book, p.claimed ≤ p.bought ∧ p.refunded ≤ p.paid
  exclusive : s.phase ≠ .seeded → s.claimed = 0
  noRefunds : s.phase ≠ .refundable → s.refunded = 0
  funded : reserve s ≤ s.inventory

/-- The last four indices are payments in and out, then sale tokens in and
out. A combined finalization is a close, optional deposit and activation
in one atomic batch. Pre-funding may occur before full sale coverage. -/
inductive Step (hard : Nat) (s : Sale) : Sale → Nat → Nat → Nat → Nat → Prop
  | contribute (paid bought : Nat) (enabled : s.phase = .collecting)
      (room : s.raised + paid ≤ hard) :
      Step hard s { s with
        book := ⟨paid, bought, 0, 0⟩ :: s.book,
        raised := s.raised + paid, sold := s.sold + bought } paid 0 0 0
  | close (soft deadline : Nat) (enabled : s.phase = .collecting) :
      Step hard s { s with phase := if soft ≤ s.raised then .ready deadline else .refundable } 0 0 0 0
  | expire (deadline now : Nat) (waiting : s.phase = .ready deadline) (late : deadline < now) :
      Step hard s { s with phase := .refundable } 0 0 0 0
  | deposit (claims seed : Nat) :
      Step hard s { s with inventory := s.inventory + claims, seed := s.seed + seed } 0 0 (claims + seed) 0
  | activate (deadline now base quote : Nat) (waiting : s.phase = .ready deadline)
      (live : now ≤ deadline) (pay : base ≤ s.raised) (tokens : quote ≤ s.seed)
      (full : s.sold ≤ s.inventory) :
      Step hard s { s with phase := .seeded, seed := s.seed - quote }
        0 (base + (s.raised - base)) 0 quote
  | claim (l : Book) (p : Allocation) (u : Book) (slot : s.book = l ++ p :: u)
      (live : s.phase = .seeded) (amount : Nat)
      (more : p.claimed < amount) (vest : amount ≤ p.bought) :
      Step hard s { s with
        book := l ++ { p with claimed := amount } :: u,
        claimed := s.claimed + (amount - p.claimed),
        inventory := s.inventory - (amount - p.claimed) } 0 0 0 (amount - p.claimed)
  | refund (l : Book) (p : Allocation) (u : Book) (slot : s.book = l ++ p :: u)
      (failed : s.phase = .refundable) (fresh : p.refunded = 0) (price : 0 < p.paid) :
      Step hard s { s with
        book := l ++ { p with refunded := p.paid } :: u,
        refunded := s.refunded + p.paid } 0 p.paid 0 0
  | withdraw (final : s.phase = .seeded ∨ s.phase = .refundable) :
      Step hard s { s with inventory := reserve s, seed := 0 } 0 0 0
        (s.inventory - reserve s + s.seed)

variable {hard : Nat} {s t : Sale} {i o x y : Nat}

private theorem sum_le (f g : Allocation → Nat) (xs : Book)
    (le : ∀ p ∈ xs, f p ≤ g p) : total f xs ≤ total g xs := by
  induction xs with
  | nil => simp [total]
  | cons p xs ih =>
    simp only [total, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (le p (by simp)) (ih fun q h => le q (by simp [h]))

/-- The next payment is covered before testing inventory, even immediately
after an owner withdrew every free token. -/
theorem available {l u : Book} {p : Allocation} (v : Valid hard s) (slot : s.book = l ++ p :: u) :
    (s.phase = .seeded → p.bought - p.claimed ≤ reserve s ∧ p.refunded = 0) ∧
    (s.phase = .refundable → p.paid - p.refunded ≤ cash s ∧ p.claimed = 0) := by
  have all := v.consistent
  rw [slot] at all
  have sides (xs : Book) (part : ∀ q ∈ xs, q ∈ l ++ p :: u) :
      total Allocation.claimed xs ≤ total Allocation.bought xs ∧
      total Allocation.refunded xs ≤ total Allocation.paid xs :=
    ⟨sum_le _ _ _ fun q h => (all q (part q h)).1, sum_le _ _ _ fun q h => (all q (part q h)).2⟩
  have left := sides l fun q h => by simp [h]
  have right := sides u fun q h => by simp [h]
  have raised := v.received
  have sold := v.sold
  have claimed := v.claimed
  have refunded := v.refunded
  simp [slot, total] at raised sold claimed refunded left right
  constructor
  · intro live
    have none := v.noRefunds (by simp [live])
    simp only [reserve, live, ite_true]
    omega
  · intro failed
    have none := v.exclusive (by simp [failed])
    simp [cash, failed]
    omega

private theorem update {l u : Book} {p p' : Allocation} (slot : s.book = l ++ p :: u)
    (v : Valid hard s) (claim : p'.claimed ≤ p'.bought) (refund : p'.refunded ≤ p'.paid) :
    ∀ q ∈ l ++ p' :: u, q.claimed ≤ q.bought ∧ q.refunded ≤ q.paid := by
  intro q mem
  simp only [List.mem_append, List.mem_cons] at mem
  rcases mem with h | rfl | h
  · exact v.consistent q (by simp [slot, h])
  · exact ⟨claim, refund⟩
  · exact v.consistent q (by simp [slot, h])

theorem preserves (v : Valid hard s) (op : Step hard s t i o x y) :
    Valid hard t ∧ cash t + o = cash s + i ∧ stock t + y = stock s + x := by
  have issue := v.sold
  have received := v.received
  have spent := v.claimed
  have paid := v.refunded
  have funded := v.funded
  cases op with
  | contribute p q collecting room =>
    have none := v.noRefunds (by simp [collecting])
    have first := v.exclusive (by simp [collecting])
    refine ⟨⟨?_, ?_, ?_, ?_, room, ?_, fun _ => first, fun _ => none, ?_⟩, ?_, rfl⟩
    · simp [total, received, Nat.add_comm]
    · simp [total, issue, Nat.add_comm]
    · simp [total, spent]
    · simp [total, paid]
    · intro a h
      rcases List.mem_cons.mp h with rfl | member
      · simp
      exact v.consistent a member
    · simp [reserve, collecting]
    · simp [cash, none, collecting]
  | close soft deadline collecting =>
    have none := v.noRefunds (by simp [collecting])
    have first := v.exclusive (by simp [collecting])
    refine ⟨⟨received, issue, spent, paid, v.cap, v.consistent,
      fun _ => first, fun _ => none, ?_⟩, ?_, rfl⟩
    · by_cases h : soft ≤ s.raised <;> simp [reserve, h]
    · unfold cash
      dsimp only
      split <;> simp [collecting]
  | expire deadline now waiting late =>
    have first := v.exclusive (by simp [waiting])
    refine ⟨⟨received, issue, spent, paid, v.cap, v.consistent,
      fun _ => first, by simp, by simp [reserve]⟩, by simp [cash, waiting], rfl⟩
  | deposit claims seed =>
    exact ⟨⟨received, issue, spent, paid, v.cap, v.consistent,
      v.exclusive, v.noRefunds, Nat.le_trans funded (Nat.le_add_right _ _)⟩,
      rfl, by simp only [stock]; omega⟩
  | activate deadline now base quote waiting live pay tokens full =>
    have none := v.noRefunds (by simp [waiting])
    refine ⟨⟨received, issue, spent, paid, v.cap, v.consistent,
      by simp, fun _ => none, ?_⟩, ?_, ?_⟩
    · exact Nat.le_trans (Nat.sub_le _ _) full
    · simp [cash, waiting, none]
      omega
    · simp only [stock]
      omega
  | claim l p u slot live amount more vest =>
    have enough := (available v slot).1 live
    have consistent := update (p' := { p with claimed := amount }) slot v vest (by simp [enough.2])
    refine ⟨⟨?_, ?_, ?_, ?_, v.cap, consistent, by simp [live], v.noRefunds, ?_⟩, rfl, ?_⟩
    · simp [total, received, slot]
    · simp [total, issue, slot]
    · simp [total, spent, slot]
      omega
    · simp [total, paid, slot]
    · simp [reserve, live] at funded ⊢
      omega
    · simp only [stock]
      omega
  | refund l p u slot failed fresh price =>
    have enough := (available v slot).2 failed
    have consistent := update (p' := { p with refunded := p.paid }) slot v (by simp [enough.2]) (by simp)
    refine ⟨⟨?_, ?_, ?_, ?_, v.cap, consistent, v.exclusive, by simp [failed], funded⟩, ?_, rfl⟩
    · simp [total, received, slot]
    · simp [total, issue, slot]
    · simp [total, spent, slot]
    · simp [total, paid, slot, fresh]
      omega
    · simp [cash, failed, fresh] at enough ⊢
      omega
  | withdraw final =>
    exact ⟨⟨received, issue, spent, paid, v.cap, v.consistent, v.exclusive,
      v.noRefunds, Nat.le_refl _⟩, rfl, by simp only [stock]; omega⟩

/-- The two incoming totals include the portion of a launch mint kept
by the factory. The outgoing totals include the two seed transfers. -/
inductive History (hard : Nat) : Sale → Nat → Nat → Nat → Nat → Prop
  | start (claims seed : Nat) : History hard (initial claims seed) 0 0 (claims + seed) 0
  | extend {s t : Sale} {a b c d i o x y : Nat} :
      History hard s a b c d → Step hard s t i o x y →
      History hard t (a + i) (b + o) (c + x) (d + y)

theorem accounting (h : History hard s i o x y) :
    Valid hard s ∧ cash s + o = i ∧ stock s + y = x ∧ s.raised = i := by
  induction h with
  | start claims seed =>
    refine ⟨?_, rfl, rfl, rfl⟩
    constructor <;> simp [initial, total, reserve]
  | extend _ step ih =>
    obtain ⟨valid, net, inventory⟩ := preserves ih.1 step
    obtain ⟨_, before, tokens, raised⟩ := ih
    refine ⟨valid, by omega, by omega, ?_⟩
    cases step <;> simp [raised]

/-- Once the owner takes all free inventory, the part left for buyers
is still enough to satisfy every remaining entitlement in aggregate. -/
theorem after_withdrawal (h : History hard s i o x y)
    (finish : s.phase = .seeded ∨ s.phase = .refundable) :
    let t := { s with inventory := reserve s, seed := 0 }
    Valid hard t ∧ stock t = reserve s ∧ cash t = cash s ∧
    ∀ l p u, s.book = l ++ p :: u →
      (s.phase = .seeded → p.bought - p.claimed ≤ stock t ∧ p.refunded = 0) ∧
      (s.phase = .refundable → p.paid - p.refunded ≤ cash t ∧ p.claimed = 0) := by
  have v := (accounting h).1
  exact ⟨(preserves v (.withdraw finish)).1, rfl, rfl, fun _ _ _ slot => available v slot⟩

theorem terminal {i o x y : Nat} (op : Step hard s t i o x y)
    (done : s.phase = .seeded ∨ s.phase = .refundable) : t.phase = s.phase := by
  cases op <;> first | rfl | grind

open Ledger Accounting

variable {n : Nat}

/-- Attribute the ledger operations of a sale, including its nested
transfers. A fresh token sale can mint more than the retained inventory:
the same excess has to be credited to the factory and sent to treasury. -/
structure Receipt (n : Nat) where
  sale : Sale
  payment : Asset
  token : Asset
  hardCap : Nat
  raised : Nat
  released : Nat
  deposited : Nat
  delivered : Nat
  excess : Nat
  ops : List (Op n)

def amounts (r : Receipt n) (a : Asset) (base quote : Nat) :=
  (if a = r.payment then base else 0) + (if a = r.token then quote else 0)

def retained (r : Receipt n) (a : Asset) :=
  amounts r a (cash r.sale) (stock r.sale)

structure Matches (v : Fin n) (r : Receipt n) : Prop where
  history : History r.hardCap r.sale r.raised r.released r.deposited r.delivered
  incoming : ∀ a, sumFor a (credit v) r.ops = amounts r a r.raised (r.deposited + r.excess)
  outgoing : ∀ a, sumFor a (debit v) r.ops = amounts r a r.released (r.delivered + r.excess)

private theorem net {r : Receipt n} {v : Fin n} (ok : Matches v r) (a : Asset) :
    sumFor a (credit v) r.ops = sumFor a (debit v) r.ops + retained r a := by
  obtain ⟨_, money, tokens, _⟩ := accounting ok.history
  rw [ok.incoming, ok.outgoing, retained]
  unfold amounts
  split <;> split <;> omega

def factoryHeld (rs : List (Receipt n)) (a : Asset) := (rs.map (fun r => retained r a)).sum

private theorem combine (rs : List (Receipt n)) {v : Fin n} (ok : ∀ r ∈ rs, Matches v r) (a : Asset) :
    sumFor a (credit v) (rs.flatMap Receipt.ops) =
      sumFor a (debit v) (rs.flatMap Receipt.ops) + factoryHeld rs a := by
  induction rs with
  | nil => simp [sumFor, factoryHeld]
  | cons r rs ih =>
    have first := net (ok r (by simp)) a
    have rest := ih fun q h => ok q (by simp [h])
    simp [factoryHeld, sumFor] at first rest ⊢
    omega

private theorem reorder {ops other : List (Op n)} (order : ops.Perm other)
    (a : Asset) (f : Action n → Nat) : sumFor a f ops = sumFor a f other := by
  induction order with
  | nil => rfl
  | cons _ _ ih => simp [sumFor] at ih ⊢; exact ih
  | swap => simp [sumFor, Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Successful arbitrary interleavings preserve all attributed holdings
even when sales use the same asset or exchange the roles of two assets.
The correspondence between asset legs and receipts is a premise. -/
theorem factory_balance {v : Fin n} {auth : Admit n} {before after : State n}
    {ops : List (Op n)} (rs : List (Receipt n)) (ok : ∀ r ∈ rs, Matches v r)
    (order : ops.Perm (rs.flatMap Receipt.ops)) (done : run auth before ops = some after)
    (a : Asset) :
    after.balance a v = before.balance a v + factoryHeld rs a := by
  have eq := (exact_batch a v done).1
  rw [reorder order a (debit v), reorder order a (credit v), combine rs ok a] at eq
  omega

end SoraSwap.Launchpad
