import SoraSwap.Ledger
import SoraSwap.Pricing

/-!
Successful calls of conditional_escrow.ko and settlement_router.ko. Use separate
books for their separate ID spaces. Assume authenticated callers and trigger
delivery, host permission checks, stable asset ticks in units of 10⁻²⁸,
representable arithmetic and atomic ledger effects. Receipts include observed
call arguments and slot as well as the stored status and fill data. A solver
may be the owner. In that case the recorded output causes no output transfer.
-/
namespace SoraSwap.Escrow

variable {n : Nat}

structure Config (n : Nat) where
  custody : Fin n
  fees : Fin n
  tick : Ledger.Asset → Nat
  positive : ∀ a, 0 < tick a

inductive Kind (n : Nat) where
  | escrow (taker : Fin n) (code : Nat)
  | intent (output : Ledger.Asset) (minimum bps nonce : Nat)

structure Offer (n : Nat) where
  owner : Fin n
  asset : Ledger.Asset
  amount : Nat
  expiry : Nat
  kind : Kind n

def Valid (c : Config n) (o : Offer n) (slot : Nat) : Prop :=
  0 < o.amount ∧ match o.kind with
  | .escrow _ code => 0 < code ∧ (o.expiry = 0 ∨ slot ≤ o.expiry)
  | .intent output minimum bps _ =>
    o.asset ≠ output ∧ 0 < minimum ∧ bps ≤ 10000 ∧ slot ≤ o.expiry ∧ c.tick o.asset ∣ o.amount

inductive Outcome where
  | accepted (code : Nat) (triggered : Bool)
  | cancelled
  | refunded
  | filled (output fee : Nat)

structure Receipt (n : Nat) where
  caller : Fin n
  slot : Nat
  outcome : Outcome

abbrev L (n : Nat) := Ledger.State n

/-- Both transfer helpers skip zero and reject a positive self-transfer. -/
def Move (auth : Ledger.Admit n) (l : L n) (coin : Ledger.Asset) (x y : Fin n)
    (q : Nat) (l' : L n) :=
  if q = 0 then l' = l else x ≠ y ∧ Ledger.step auth l ⟨coin, .transfer x y q⟩ = some l'

variable {auth : Ledger.Admit n} {l l' : L n} {coin : Ledger.Asset} {x y : Fin n} {q : Nat}

theorem transfer_exact (h : Move auth l coin x y q l') :
    (∀ i, l'.balance coin i + (if i = x then q else 0) =
      l.balance coin i + (if i = y then q else 0)) ∧
    (∀ b, b ≠ coin → l'.balance b = l.balance b) ∧ l'.supply = l.supply ∧
    (Ledger.Backed l → Ledger.Backed l') := by
  unfold Move at h
  split at h
  · next zero => simp [zero, h]
  · obtain ⟨_, moved⟩ := h
    refine ⟨fun i => ((Ledger.exact_step moved).2.1 i).2,
      fun b diff => (Ledger.frame moved b diff).2.2, ?_, Ledger.preserves moved⟩
    funext b
    by_cases same : b = coin
    · subst b
      simpa [Ledger.issued, Ledger.destroyed] using (Ledger.exact_step moved).2.2
    · exact (Ledger.frame moved b same).2.1

def fee (c : Config n) (o : Offer n) (bps : Nat) :=
  Pricing.down (o.amount * bps) 10000 (c.tick o.asset)

inductive Resolve (c : Config n) (auth : Ledger.Admit n) (o : Offer n) (l : L n) :
    Receipt n → L n → Prop where
  | accept (caller taker : Fin n) (slot code : Nat) (triggered : Bool) (out : L n)
      (condition : o.kind = .escrow taker code)
      (authorized : triggered ∨ caller = taker)
      (live : o.expiry = 0 ∨ slot ≤ o.expiry)
      (paid : Move auth l o.asset c.custody taker o.amount out) :
      Resolve c auth o l ⟨caller, slot, .accepted code triggered⟩ out
  | cancel (slot : Nat) (out : L n)
      (paid : Move auth l o.asset c.custody o.owner o.amount out) :
      Resolve c auth o l ⟨o.owner, slot, .cancelled⟩ out
  | refund (caller taker : Fin n) (slot code : Nat) (out : L n)
      (escrow : o.kind = .escrow taker code) (expired : 0 < o.expiry ∧ o.expiry < slot)
      (paid : Move auth l o.asset c.custody o.owner o.amount out) :
      Resolve c auth o l ⟨caller, slot, .refunded⟩ out
  | fill (solver : Fin n) (slot output minimum bps nonce amount : Nat) (a b out : L n)
      (terms : o.kind = .intent output minimum bps nonce)
      (price : minimum ≤ amount) (live : slot ≤ o.expiry) (distinct : solver ≠ c.custody)
      (precision : c.tick output ∣ amount)
      (delivery : Move auth l output solver o.owner (if solver = o.owner then 0 else amount) a)
      (net : Move auth a o.asset c.custody solver (o.amount - fee c o bps) b)
      (charge : Move auth b o.asset c.custody c.fees (fee c o bps) out) :
      Resolve c auth o l ⟨solver, slot, .filled amount (fee c o bps)⟩ out

variable {c : Config n} {o : Offer n} {receipt : Receipt n}

theorem escrow_exact {taker : Fin n} {code : Nat} (terms : o.kind = .escrow taker code)
    (h : Resolve c auth o l receipt l') :
    let beneficiary := match receipt.outcome with
      | .accepted .. => taker
      | _ => o.owner
    Move auth l o.asset c.custody beneficiary o.amount l' ∧
    match receipt.outcome with
    | .accepted supplied triggered =>
      supplied = code ∧ (triggered ∨ receipt.caller = taker) ∧
        (o.expiry = 0 ∨ receipt.slot ≤ o.expiry)
    | .cancelled => receipt.caller = o.owner
    | .refunded => 0 < o.expiry ∧ o.expiry < receipt.slot
    | .filled .. => False := by
  cases h <;> simp_all

theorem cancellation_exact {caller : Fin n} {slot : Nat}
    (h : Resolve c auth o l ⟨caller, slot, .cancelled⟩ l') :
    caller = o.owner ∧ Move auth l o.asset c.custody caller o.amount l' := by
  cases h with
  | cancel _ _ paid => exact ⟨rfl, paid⟩

/-- Pointwise deltas include solver = owner and solver = fee account. -/
theorem fill_exact {solver : Fin n} {opened slot output minimum bps nonce amount cost : Nat}
    (valid : Valid c o opened) (terms : o.kind = .intent output minimum bps nonce)
    (h : Resolve c auth o l ⟨solver, slot, .filled amount cost⟩ l') :
    solver ≠ c.custody ∧ minimum ≤ amount ∧ slot ≤ o.expiry ∧ c.tick output ∣ amount ∧
    cost = fee c o bps ∧ cost ≤ o.amount ∧ o.amount - cost + cost = o.amount ∧
    c.tick o.asset ∣ cost ∧ c.tick o.asset ∣ (o.amount - cost) ∧
    (∀ i, l'.balance o.asset i + (if i = c.custody then o.amount else 0) =
      l.balance o.asset i + (if i = solver then o.amount - cost else 0) +
        (if i = c.fees then cost else 0)) ∧
    (∀ i, l'.balance output i + (if i = solver then amount else 0) =
      l.balance output i + (if i = o.owner then amount else 0)) := by
  simp [Valid, terms] at valid
  obtain ⟨_, diff, _, range, _, exactInput⟩ := valid
  cases h with
  | fill _ _ _ _ _ _ _ a b _ offered price live distinct precision delivery net charge =>
    rw [terms] at offered
    cases offered
    obtain ⟨cap, split, exactFee, exactNet⟩ :=
      Pricing.split_bps o.amount bps _ range (c.positive _) exactInput
    refine ⟨distinct, price, live, precision, rfl, cap, split, exactFee, exactNet, ?_, ?_⟩
    · intro i
      have solverPaid := (transfer_exact net).1 i
      have feesPaid := (transfer_exact charge).1 i
      rw [(transfer_exact delivery).2.1 _ diff] at solverPaid
      change o.amount - fee c o bps + fee c o bps = o.amount at split
      by_cases eq : i = c.custody <;> simp only [eq, ite_true, ite_false] at * <;> omega
    · intro i
      rw [(transfer_exact charge).2.1 _ (Ne.symm diff), (transfer_exact net).2.1 _ (Ne.symm diff)]
      have eq := (transfer_exact delivery).1 i
      by_cases self : solver = o.owner <;> simp_all

structure Row (n : Nat) where
  terms : Offer n
  opened : Nat
  result : Option (Receipt n)

structure State (n : Nat) where
  ledger : L n
  book : Nat → Option (Row n)

def write (s : State n) (id : Nat) (r : Row n) (out : L n) : State n :=
  ⟨out, fun k => if k = id then some r else s.book k⟩

/-- The owner on funding is the authenticated caller. A completion must
    use the stored offer, and writes its receipt under exactly that ID. -/
inductive Step (c : Config n) (auth : Ledger.Admit n) (s : State n) (id : Nat) :
    Option (Receipt n) → State n → Prop where
  | fund (o : Offer n) (slot : Nat) (out : L n) (fresh : s.book id = none)
      (valid : Valid c o slot)
      (paid : Move auth s.ledger o.asset o.owner c.custody o.amount out) :
      Step c auth s id none (write s id ⟨o, slot, none⟩ out)
  | finish (o : Offer n) (slot : Nat) (r : Receipt n) (out : L n)
      (found : s.book id = some ⟨o, slot, none⟩)
      (paid : Resolve c auth o s.ledger r out) :
      Step c auth s id (some r) (write s id ⟨o, slot, some r⟩ out)

variable {s t u v : State n} {id : Nat} {result : Option (Receipt n)}

theorem receipt_binding (h : Step c auth s id (some receipt) t) :
    ∃ offer slot, s.book id = some ⟨offer, slot, none⟩ ∧
      t.book id = some ⟨offer, slot, some receipt⟩ ∧ Resolve c auth offer s.ledger receipt t.ledger := by
  cases h with
  | finish o slot _ _ found paid => exact ⟨o, slot, found, by simp [write], paid⟩

inductive Run (c : Config n) : State n → State n → Prop where
  | refl (s : State n) : Run c s s
  | next {s t u : State n} {auth : Ledger.Admit n} {id : Nat} {result : Option (Receipt n)}
      (prior : Run c s t) (step : Step c auth t id result u) : Run c s u

def Sound (c : Config n) (s : State n) :=
  Ledger.Backed s.ledger ∧ ∀ i row, s.book i = some row → Valid c row.terms row.opened

private theorem stable (h : Resolve c auth o l receipt l') :
    l'.supply = l.supply ∧ (Ledger.Backed l → Ledger.Backed l') := by
  cases h with
  | fill _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ delivery net charge =>
    obtain ⟨e₁, b₁⟩ := (transfer_exact delivery).2.2
    obtain ⟨e₂, b₂⟩ := (transfer_exact net).2.2
    obtain ⟨e₃, b₃⟩ := (transfer_exact charge).2.2
    exact ⟨e₃.trans (e₂.trans e₁), b₃ ∘ b₂ ∘ b₁⟩
  | _ => rename_i paid; exact (transfer_exact paid).2.2

theorem conservation (hs : Sound c s) (h : Run c s t) :
    Sound c t ∧ t.ledger.supply = s.ledger.supply := by
  induction h with
  | refl => exact ⟨hs, rfl⟩
  | @next _ _ _ k _ _ step ih =>
    obtain ⟨⟨backed, valid⟩, eq⟩ := ih
    cases step with
    | fund offer slot _ _ ok paid =>
      obtain ⟨same, next⟩ := (transfer_exact paid).2.2
      refine ⟨⟨next backed, ?_⟩, same.trans eq⟩
      intro i row found
      by_cases key : i = k
      · simp [write, key] at found
        subst row; exact ok
      · exact valid i row (by simpa [write, key] using found)
    | finish offer slot _ _ old paid =>
      obtain ⟨same, next⟩ := stable paid
      refine ⟨⟨next backed, ?_⟩, same.trans eq⟩
      intro i row found
      by_cases key : i = k
      · simp [write, key] at found
        subst row; exact valid k ⟨offer, slot, none⟩ old
      · exact valid i row (by simpa [write, key] using found)

/-- Once cancelled, accepted, refunded or filled, the ID cannot be funded
    again or used for another completion, even across intervening calls. -/
theorem single_completion (first : Step c auth s id (some receipt) t) (later : Run c t u)
    (other : Ledger.Admit n) : ¬ Step c other u id result v := by
  obtain ⟨offer, slot, _, saved, _⟩ := receipt_binding first
  have permanent : u.book id = some ⟨offer, slot, some receipt⟩ := by
    clear first
    induction later with
    | refl => exact saved
    | @next _ _ _ k _ _ step ih =>
      cases step with
      | fund _ _ _ fresh _ _ =>
        have diff : id ≠ k := by grind
        simpa [write, diff] using ih
      | finish _ _ _ _ found _ =>
        have diff : id ≠ k := by grind
        simpa [write, diff] using ih
  intro second
  cases second <;> grind

end SoraSwap.Escrow
