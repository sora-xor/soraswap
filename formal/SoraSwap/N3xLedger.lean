import SoraSwap.Accounting
import SoraSwap.N3x

/-!
Couple N3X nominal backing to the ordered principal operations in the hub.
Amounts are common units. The three stable definitions may alias. Each
vault balance includes all matching basket legs and any initial surplus.
The accounting equalities remain valid even for a self-referential basket,
but then offer no independent collateral guarantee.
-/
namespace SoraSwap.N3xLedger
open Ledger Accounting

variable {n : Nat}

structure Hub (n : Nat) where
  ticks : N3x.Ticks
  a : Asset
  b : Asset
  c : Asset
  token : Asset
  vault : Fin n
  surplus : Asset → Nat

def totalAt (h : Hub n) (coin : Asset) (x y z : Nat) :=
  (if h.a = coin then x else 0) + (if h.b = coin then y else 0) + (if h.c = coin then z else 0)

structure Bound (h : Hub n) (s : N3x.State) (l : State n) : Prop where
  valid : N3x.Valid h.ticks s
  supply : l.supply h.token = s.total
  balance : ∀ coin, l.balance coin h.vault =
    h.surplus coin + totalAt h coin s.a.custody s.b.custody s.c.custody

variable {h : Hub n} {s t : N3x.State} {l m : State n} {auth : Admit n}

theorem initial (zero : l.supply h.token = 0)
    (held : ∀ coin, l.balance coin h.vault = h.surplus coin) : Bound h N3x.initial l :=
  ⟨N3x.empty _, zero, fun coin => by simp [held, totalAt, N3x.initial]⟩

def move (a : Asset) (x y : Fin n) (q : Nat) : List (Op n) :=
  if q > 0 then [⟨a, .transfer x y q⟩] else []

def send (h : Hub n) (fromAccount toAccount : Fin n) (x y z : Nat) : List (Op n) :=
  move h.a fromAccount toAccount x ++ move h.b fromAccount toAccount y ++
    move h.c fromAccount toAccount z

theorem append (a : Asset) (f : Action n → Nat) (xs ys : List (Op n)) :
    sumFor a f (xs ++ ys) = sumFor a f xs + sumFor a f ys := by simp [sumFor]

private theorem sum_move (coin a : Asset) (x y : Fin n) (q : Nat) (f : Action n → Nat)
    (zero : f (.transfer x y 0) = 0) :
    sumFor coin f (move a x y q) = if a = coin then f (.transfer x y q) else 0 := by
  cases q <;> simp [move, sumFor, zero]

theorem inFlow (coin : Asset) (x y i : Fin n) (q r v : Nat) :
    sumFor coin (credit i) (send h x y q r v) =
      if i = y then totalAt h coin q r v else 0 := by
  unfold send
  rw [append, append, sum_move _ _ _ _ _ _ (by simp [credit]),
    sum_move _ _ _ _ _ _ (by simp [credit]), sum_move _ _ _ _ _ _ (by simp [credit])]
  by_cases eq : i = y <;> simp [totalAt, credit, eq]

theorem outFlow (coin : Asset) (x y i : Fin n) (q r v : Nat) :
    sumFor coin (debit i) (send h x y q r v) =
      if i = x then totalAt h coin q r v else 0 := by
  unfold send
  rw [append, append, sum_move _ _ _ _ _ _ (by simp [debit]),
    sum_move _ _ _ _ _ _ (by simp [debit]), sum_move _ _ _ _ _ _ (by simp [debit])]
  by_cases eq : i = x <;> simp [totalAt, debit, eq]

private theorem noIssue (coin : Asset) (x y : Fin n) (q r v : Nat) :
    sumFor coin issued (send h x y q r v) = 0 := by
  unfold send
  rw [append, append, sum_move _ _ _ _ _ _ rfl, sum_move _ _ _ _ _ _ rfl, sum_move _ _ _ _ _ _ rfl]
  simp [issued]

private theorem noBurn (coin : Asset) (x y : Fin n) (q r v : Nat) :
    sumFor coin destroyed (send h x y q r v) = 0 := by
  unfold send
  rw [append, append, sum_move _ _ _ _ _ _ rfl, sum_move _ _ _ _ _ _ rfl, sum_move _ _ _ _ _ _ rfl]
  simp [destroyed]

def payout (leg : N3x.Leg) (amount supply rate tick : Nat) :=
  N3x.contribution (N3x.gross leg amount supply tick) rate tick

/-- Admitted calls in source order. Fee claims allow any non-vault
recipient. The caller's owner and access checks only restrict this set. -/
inductive Call (auth : Admit n) (h : Hub n) (s : N3x.State) (l : State n) :
    N3x.State → State n → Prop
  | deposit {m : State n} (user : Fin n) (sep : h.vault ≠ user) (x y z rate : Nat)
      (bps : rate < 10000) (dx : h.ticks.a ∣ x) (dy : h.ticks.b ∣ y) (dz : h.ticks.c ∣ z)
      (room : N3x.weight s + N3x.netIn h.ticks x y z rate ≤ N3x.cap)
      (ok : run auth l (send h user h.vault x y z ++ [⟨h.token, .mint user
        (Pricing.down (N3x.netIn h.ticks x y z rate) 1 h.ticks.hub)⟩]) = some m) :
      Call auth h s l (N3x.mint h.ticks s x y z rate) m
  | redeem {m : State n} (user : Fin n) (sep : h.vault ≠ user) (q rate : Nat)
      (bps : rate < 10000) (precise : h.ticks.hub ∣ q) (pos : 0 < s.total) (le : q ≤ s.total)
      (ok : run auth l ([⟨h.token, .burn user q⟩] ++ send h h.vault user
        (payout s.a q s.total rate h.ticks.a) (payout s.b q s.total rate h.ticks.b)
        (payout s.c q s.total rate h.ticks.c)) = some m) :
      Call auth h s l (N3x.redeem h.ticks s q rate) m
  | collect {m : State n} (recipient : Fin n) (sep : h.vault ≠ recipient)
      (ok : run auth l (send h h.vault recipient s.a.fees s.b.fees s.c.fees) = some m) :
      Call auth h s l (N3x.claim s) m
  | unchanged : Call auth h s l s l

private theorem add (h : Hub n) (a : Asset) {x y z d e f p q r : Nat}
    (one : x + d = p) (two : y + e = q) (three : z + f = r) :
    totalAt h a x y z + totalAt h a d e f = totalAt h a p q r := by
  subst p q r
  unfold totalAt
  split <;> split <;> split <;> omega

theorem preserves (before : Bound h s l) (call : Call auth h s l t m) : Bound h t m := by
  cases call with
  | unchanged => exact before
  | deposit user sep x y z rate bps dx dy dz room ok =>
    refine ⟨N3x.preserves before.valid (.deposit x y z rate bps dx dy dz room), ?_, ?_⟩
    · have supply := (exact_batch h.token h.vault ok).2
      rw [append, append, noBurn, noIssue] at supply
      simpa [sumFor, issued, destroyed, before.supply, N3x.mint] using supply
    · intro a
      have eq := (exact_batch a h.vault ok).1
      rw [append, append, outFlow, inFlow] at eq
      simp [sumFor, credit, debit, sep, before.balance] at eq
      rw [eq, Nat.add_assoc]
      congr 1
      exact add _ _ rfl rfl rfl
  | redeem user sep q rate bps precise pos le ok =>
    refine ⟨N3x.preserves before.valid (.burn q rate bps precise pos le), ?_, ?_⟩
    · have supply := (exact_batch h.token h.vault ok).2
      rw [append, append, noBurn, noIssue] at supply
      simp [sumFor, issued, destroyed, before.supply] at supply
      simp only [N3x.redeem]
      omega
    · intro a
      have eq := (exact_batch a h.vault ok).1
      rw [append, append, outFlow, inFlow] at eq
      simp [sumFor, credit, debit, sep, before.balance] at eq
      obtain ⟨ta, tb, tc, _⟩ := h.ticks.positive
      have combine := add h a (N3x.release_covered before.valid.a ta bps pos le).2
        (N3x.release_covered before.valid.b tb bps pos le).2
        (N3x.release_covered before.valid.c tc bps pos le).2
      rw [← combine, ← Nat.add_assoc] at eq
      exact Nat.add_right_cancel eq
  | collect recipient sep ok =>
    refine ⟨N3x.preserves before.valid .collect, ?_, ?_⟩
    · have eq := (exact_batch h.token h.vault ok).2
      rw [noBurn, noIssue] at eq
      simpa [N3x.claim, before.supply] using eq
    · intro a
      have eq := (exact_batch a h.vault ok).1
      rw [outFlow, inFlow] at eq
      have combine := add h a (N3x.fees_once before.valid.a).2.1
        (N3x.fees_once before.valid.b).2.1 (N3x.fees_once before.valid.c).2.1
      simp [sep, before.balance] at eq
      rw [← combine, ← Nat.add_assoc] at eq
      exact Nat.add_right_cancel eq

inductive History (auth : Admit n) (h : Hub n) : N3x.State → State n → Prop
  | start {l : State n} (zero : l.supply h.token = 0)
      (held : ∀ coin, l.balance coin h.vault = h.surplus coin) : History auth h N3x.initial l
  | extend {s t : N3x.State} {l m : State n} :
      History auth h s l → Call auth h s l t m → History auth h t m

theorem invariant (r : History auth h s l) : Bound h s l := by
  induction r with
  | start zero held => exact initial zero held
  | extend _ op ih => exact preserves ih op

/-- Every matching leg is counted, including repeated IDs. In particular
paying all fees never consumes principal or the starting surplus. -/
theorem custody (r : History auth h s l) :
    l.supply h.token ≤ N3x.weight s ∧
    ∀ a, l.balance a h.vault = h.surplus a +
      totalAt h a s.a.basket s.b.basket s.c.basket + totalAt h a s.a.fees s.b.fees s.c.fees := by
  have b := invariant r
  refine ⟨b.supply.symm ▸ b.valid.backed, fun a => ?_⟩
  rw [b.balance, Nat.add_assoc, add _ _ b.valid.a.1.symm b.valid.b.1.symm b.valid.c.1.symm]

end SoraSwap.N3xLedger
