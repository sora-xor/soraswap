/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMoveSpec
import SoraSwap.OperationDelta
import SoraSwap.FundingTransfers

/-!
Atomic execution of private transfer helpers under a fixed read environment.
The authorization predicate receives the intermediate state at each send.
Guard errors, funding and host refusals all abort the enclosing transaction.
-/
namespace SoraSwap.CodeMoveLedger
open CodeMoveSpec
open Ledger (State Asset Op Admit Backed)

variable {n : Nat} {h g : Host} {c : Call n} {xs first last : List (Call n)}
  {auth other : Admit n} {s t u : State n}

def step (auth : Admit n) (h : Host) (s : State n) (c : Call n) : Option (State n) :=
  match outcome h c with
  | .skip => some s
  | .reject _ => none
  | .send => Ledger.step auth s (op h c)

def run (auth : Admit n) (h : Host) (s : State n) : List (Call n) → Option (State n)
  | [] => some s
  | c :: rest => (step auth h s c).bind fun t => run auth h t rest

def commit (auth : Admit n) (h : Host) (s : State n) (xs : List (Call n)) :=
  (run auth h s xs).getD s

/-- A proposal in source order. Its execution also requires all guards to pass. -/
def transfers (h : Host) (xs : List (Call n)) :=
  (xs.filter fun c => decide (outcome h c = .send)).map (op h)

def Passed (h : Host) (xs : List (Call n)) :=
  ∀ c ∈ xs, ∀ id, outcome h c ≠ .reject id

theorem step_iff : step auth h s c = some t ↔
    (outcome h c = .skip ∧ t = s) ∨
      (outcome h c = .send ∧ OperationDelta.Change auth s (op h c) t) := by
  cases e : outcome h c <;> simp [step, e, OperationDelta.step_iff, eq_comm]

theorem refused : step auth h s c = none ↔
    (∃ id, outcome h c = .reject id) ∨
    (outcome h c = .send ∧ (auth s (op h c) = false ∨ s.policy (selected h c) = .absent ∨
      amount h c = 0 ∨ s.balance (selected h c) c.source < amount h c)) := by
  cases e : outcome h c <;>
    simp [step, e, Ledger.step, Ledger.allowed, op, Nat.pos_iff_ne_zero]
  cases grant : auth s (op h c) <;>
    by_cases gone : s.policy (selected h c) = .absent <;>
    unfold op at grant <;> simp [grant, gone] <;> omega

/-- Margin can send to the same account. Admission still requires the
entire positive debit up front. No successful self-call changes any cell. -/
theorem self (eq : c.source = c.destination) : step auth h s c = some t ↔
    t = s ∧ (outcome h c = .skip ∨
      (c.kind = .margin ∧ outcome h c = .send ∧ auth s (op h c) = true ∧
      s.policy (selected h c) ≠ .absent ∧ 0 < amount h c ∧
      amount h c ≤ s.balance (selected h c) c.source)) := by
  have onlyMargin (yes : outcome h c = .send) : c.kind = .margin := by
    rw [send_iff] at yes
    cases e : c.kind <;> simp [e, eq] at yes ⊢
  rw [step_iff]
  simp only [op, ← eq, OperationDelta.self_transfer]
  constructor
  · rintro (⟨skip, rfl⟩ | ⟨yes, grant, live, pos, enough, rfl⟩)
    · exact ⟨rfl, .inl skip⟩
    · exact ⟨rfl, .inr ⟨onlyMargin yes, yes, grant, live, pos, enough⟩⟩
  · rintro ⟨rfl, skip | ⟨_, yes, grant, live, pos, enough⟩⟩
    · exact .inl ⟨skip, rfl⟩
    · exact .inr ⟨yes, grant, live, pos, enough, rfl⟩

theorem run_iff : run auth h s xs = some t ↔
    Passed h xs ∧ Ledger.run auth s (transfers h xs) = some t := by
  induction xs generalizing s with
  | nil => simp [run, Passed, transfers, Ledger.run]
  | cons c xs ih =>
    have passed : Passed h (c :: xs) ↔ (∀ id, outcome h c ≠ .reject id) ∧ Passed h xs := by
      simp [Passed]
    rw [passed, run, step]
    cases e : outcome h c with
    | skip => simpa [e, transfers] using (ih (s := s))
    | reject id => simp
    | send =>
      cases pay : Ledger.step auth s (op h c) <;>
        simp [transfers, e, Ledger.run, pay, ih]

theorem admitted : run auth h s xs = some t ↔
    Passed h xs ∧ FundingLedger.Funded s (transfers h xs) ∧
    FundingAdmission.permits auth s (transfers h xs) = true ∧
    t = FundingLedger.book s (transfers h xs) := by
  rw [run_iff, FundingAdmission.run_iff]

theorem append :
    run auth h s (first ++ last) = (run auth h s first).bind fun t => run auth h t last := by
  induction first generalizing s with
  | nil => rfl
  | cons c xs ih => simp [run, Option.bind_assoc, ih]

theorem occurrence (ok : run auth h s (first ++ c :: last) = some t)
    (send : outcome h c = .send) :
    ∃ u v, run auth h s first = some u ∧ OperationDelta.Change auth u (op h c) v ∧
      run auth h v last = some t := by
  rw [append, Option.bind_eq_some_iff] at ok
  obtain ⟨u, earlier, rest⟩ := ok
  obtain ⟨v, paid, later⟩ := Option.bind_eq_some_iff.mp rest
  refine ⟨u, v, earlier, ?_, later⟩
  simpa [step_iff, send] using paid

theorem rollback (pre : run auth h s first = some u) (bad : step auth h u c = none) :
    run auth h s (first ++ c :: last) = none ∧ commit auth h s (first ++ c :: last) = s := by
  simp [commit, append, pre, run, bad]

theorem rejected {id : Nat} (mem : c ∈ xs) (bad : outcome h c = .reject id) :
    run auth h s xs = none ∧ commit auth h s xs = s := by
  cases result : run auth h s xs with
  | none => simp [commit, result]
  | some t => exact ((run_iff.mp result).1 c mem id bad).elim

theorem sent (yes : outcome h c = .send) (paid : step auth h s c = some t)
    (apart : c.source ≠ c.destination) :
    auth s (op h c) = true ∧ 0 < amount h c ∧
    t.balance (selected h c) c.source + amount h c = s.balance (selected h c) c.source ∧
    t.balance (selected h c) c.destination = s.balance (selected h c) c.destination + amount h c := by
  have change : OperationDelta.Change auth s (op h c) t := by simpa [step_iff, yes] using paid
  refine ⟨change.grant, change.policy.2.1, ?_, ?_⟩
  · simpa [op, Ledger.debit, Ledger.credit, apart] using (change.balance c.source).2
  · simpa [op, Ledger.debit, Ledger.credit, Ne.symm apart] using (change.balance c.destination).2

/-- Gross volume at a wallet, counting the two sides of a self-transfer separately. -/
def volume (who : Call n → Fin n) (h : Host) (xs : List (Call n)) (a : Asset) (i : Fin n) :=
  (xs.map fun c =>
    if outcome h c = .send ∧ a = selected h c ∧ i = who c then amount h c else 0).sum

private theorem gross (a : Asset) (i : Fin n) :
    FundingPlan.paid (FundingLedger.change (.balance a i)) (transfers h xs) =
      volume Call.source h xs a i ∧
    FundingPlan.received (FundingLedger.change (.balance a i)) (transfers h xs) =
      volume Call.destination h xs a i := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons c xs ih =>
    obtain ⟨debits, credits⟩ := ih
    unfold FundingPlan.paid transfers volume at debits
    unfold FundingPlan.received transfers volume at credits
    cases e : outcome h c <;> simp only [FundingPlan.paid, FundingPlan.received, transfers,
      volume, List.filter_cons, e, decide_eq_true_eq, List.map_cons, List.sum_cons,
      ↓reduceIte, reduceCtorEq, debits, credits]
    all_goals by_cases hit : a = selected h c <;>
      simp [FundingLedger.change, FundingPlan.empty, Ledger.debit, Ledger.credit, op, hit]

theorem wallets (ok : run auth h s xs = some t) (a : Asset) (i : Fin n) :
    t.balance a i + volume Call.source h xs a i =
    s.balance a i + volume Call.destination h xs a i := by
  obtain ⟨_, funded, _, rfl⟩ := admitted.mp ok
  obtain ⟨paid, received⟩ := gross (xs := xs) (h := h) a i
  rw [← paid, ← received]
  exact FundingLedger.equation funded (.balance a i)

theorem conserved (auth : Admit n) (h : Host) (s : State n) (xs : List (Call n)) :
    (commit auth h s xs).policy = s.policy ∧ (commit auth h s xs).supply = s.supply ∧
    (Backed s → Backed (commit auth h s xs)) := by
  unfold commit
  cases ok : run auth h s xs with
  | none => simp
  | some t =>
    have paid := (run_iff.mp ok).2
    have moves : ∀ o ∈ transfers h xs, ∃ i j q, o.action = .transfer i j q := by
      intro o mem
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp mem
      exact ⟨c.source, c.destination, amount h c, rfl⟩
    refine ⟨?_, ?_, fun hs => ?_⟩
    · exact (congrArg State.policy (admitted.mp ok).2.2.2).trans
        (FundingTransfers.transfer_only moves s).1
    · exact (congrArg State.supply (admitted.mp ok).2.2.2).trans
        (FundingTransfers.transfer_only moves s).2
    · simpa [Ledger.commit, paid] using Ledger.batch_preserves auth (transfers h xs) hs

/-- A wallet outside all sent endpoints is unchanged on either outcome. -/
theorem untouched {a : Asset} {i : Fin n}
    (miss : ∀ c ∈ xs, outcome h c = .send → a = selected h c →
      i ≠ c.source ∧ i ≠ c.destination) :
    (commit auth h s xs).balance a i = s.balance a i := by
  unfold commit
  cases ok : run auth h s xs with
  | none => rfl
  | some t =>
    have zero : volume Call.source h xs a i = 0 ∧ volume Call.destination h xs a i = 0 := by
      clear ok
      induction xs with
      | nil => exact ⟨rfl, rfl⟩
      | cons c xs ih =>
        obtain ⟨d, r⟩ := ih (fun z mem => miss z (.tail _ mem))
        have no := miss c (.head _)
        unfold volume at d r ⊢
        simp only [List.map_cons, List.sum_cons, d, r]
        by_cases yes : outcome h c = .send <;> by_cases hit : a = selected h c
        · simp [(no yes hit).1, (no yes hit).2]
        all_goals simp [yes, hit]
    simpa [zero.1, zero.2] using wallets ok a i

/-- Dependencies follow the helper guards. For instance a skipped perps
request needs no information about the conversion service. -/
def Reads (h g : Host) (c : Call n) : Prop :=
  match c.kind with
  | .cover => c.source ≠ c.destination → h.cover = g.cover
  | .options => 0 < c.quantity → c.source ≠ c.destination → h.options = g.options
  | .margin => h.asset c.market = g.asset c.market ∧
      (h.asset c.market = true → h.vault c.market = g.vault c.market) ∧
      (h.asset c.market = true → h.vault c.market = true → h.market c.market = g.market c.market)
  | .perps => 0 < c.whole → c.source ≠ c.destination → h.convert c.whole = g.convert c.whole
  | _ => True

theorem reads (ok : Reads h g c) :
    outcome h c = outcome g c ∧ (outcome h c = .send → op h c = op g c) := by
  cases e : c.kind <;> simp [Reads, outcome, expected, flags, op, selected, amount, e] at ok ⊢
  case cover => by_cases eq : c.source = c.destination <;> simp_all
  case options =>
    by_cases pos : 0 < c.quantity <;> by_cases eq : c.source = c.destination <;> simp_all
  case margin =>
    obtain ⟨ha, hv, hm⟩ := ok
    cases a : h.asset c.market
    · simp [← ha, a]
    cases v : h.vault c.market
    · simp [← ha, ← hv a, a, v]
    · simp [← ha, ← hv a, ← hm a v, a, v]
  case perps =>
    by_cases pos : 0 < c.whole <;> by_cases eq : c.source = c.destination <;> simp [pos, eq]
    simp [ok pos eq]

/-- Equivalent read results and grants on proposed transfers suffice for
identical decisions, ordered operands and closing states, even on refusal. -/
theorem isolated (same : ∀ c ∈ xs, Reads h g c)
    (grant : ∀ c ∈ xs, outcome h c = .send → ∀ u, auth u (op h c) = other u (op h c)) :
    xs.map (outcome h) = xs.map (outcome g) ∧ transfers h xs = transfers g xs ∧
    run auth h s xs = run other g s xs ∧ commit auth h s xs = commit other g s xs := by
  suffices transfers h xs = transfers g xs ∧ run auth h s xs = run other g s xs by
    exact ⟨List.map_congr_left fun c mem => (reads (same c mem)).1, this.1, this.2,
      by rw [commit, commit, this.2]⟩
  induction xs generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons c xs ih =>
    have tail := fun u => ih (s := u) (fun z mem => same z (.tail _ mem))
      (fun z mem => grant z (.tail _ mem))
    obtain ⟨choice, operands⟩ := reads (same c (.head _))
    have eq : step auth h s c = step other g s c := by
      rw [step, step, ← choice]
      cases e : outcome h c with
      | skip | reject => rfl
      | send =>
        simp only [← operands e, Ledger.step, grant c (.head _) e]
    constructor
    · have rest := (tail s).1
      unfold transfers at rest ⊢
      cases e : outcome h c with
      | send => simp only [List.filter_cons, ← choice, e, decide_eq_true_eq, ↓reduceIte,
          List.map_cons, operands e, rest]
      | skip | reject => simpa [← choice, e] using rest
    · rw [run, run, eq]
      cases step other g s c with
      | none => rfl
      | some u => exact (tail u).2

/-- A view of the ledger can omit every balance except the source wallets
whose funding is tested. It need not include total supplies. -/
def Agree (view : Asset → Fin n → Prop) (s t : State n) :=
  ∀ a i, view a i → s.policy a = t.policy a ∧ s.balance a i = t.balance a i

variable {view : Asset → Fin n → Prop}

private theorem related (initial : Agree view s t)
    (source : outcome h c = .send → view (selected h c) c.source)
    (grant : outcome h c = .send → auth s (op h c) = other t (op h c)) :
    Option.Rel (Agree view) (step auth h s c) (step other h t c) := by
  rw [step, step]
  cases e : outcome h c with
  | reject => exact .none
  | skip => exact .some initial
  | send =>
    obtain ⟨policy, balance⟩ := initial _ _ (source e)
    have same : Ledger.step auth s (op h c) = none ↔ Ledger.step other t (op h c) = none := by
      have eq : step auth h s c = none ↔ step other h t c = none := by
        rw [refused, refused, grant e, policy, balance]
      simpa [step, e] using eq
    cases left : Ledger.step auth s (op h c) with
    | none => rw [same.mp left]; exact .none
    | some u =>
      cases right : Ledger.step other t (op h c) with
      | none => rw [same.mpr right] at left; contradiction
      | some v =>
        apply Option.Rel.some
        rw [FundingAdmission.update left, FundingAdmission.update right]
        intro a i mem
        obtain ⟨p, b⟩ := initial a i mem
        simp [FundingLedger.book, FundingLedger.advance, p, b]

/-- Variation of unobserved balances and supplies cannot change success,
failure or observed closing balances when host grants depend only on the
view. The view may contain arbitrary additional wallets of interest. -/
theorem private_wallets (initial : Agree view s t) (same : ∀ c ∈ xs, Reads h g c)
    (sources : ∀ c ∈ xs, outcome h c = .send → view (selected h c) c.source)
    (grant : ∀ c ∈ xs, outcome h c = .send → ∀ u v, Agree view u v →
      auth u (op h c) = other v (op h c)) :
    (run auth h s xs).isSome = (run other g t xs).isSome ∧
    Agree view (commit auth h s xs) (commit other g t xs) := by
  have env := isolated (s := t) (auth := other) (other := other) same (fun _ _ _ _ => rfl)
  rw [← env.2.2.1, ← env.2.2.2, commit, commit]
  suffices Option.Rel (Agree view) (run auth h s xs) (run other h t xs) by
    generalize run auth h s xs = l, run other h t xs = r at this ⊢
    cases this with
    | none => exact ⟨rfl, initial⟩
    | some final => exact ⟨rfl, final⟩
  clear same env
  induction xs generalizing s t with
  | nil => exact .some initial
  | cons c xs ih =>
    rw [run, run]
    have pair := related initial (sources c (.head _)) (fun yes => grant c (.head _) yes s t initial)
    generalize step auth h s c = l, step other h t c = r at pair ⊢
    cases pair with
    | none => exact .none
    | some mid =>
      exact ih mid (fun z mem => sources z (.tail _ mem)) (fun z mem => grant z (.tail _ mem))

end SoraSwap.CodeMoveLedger
