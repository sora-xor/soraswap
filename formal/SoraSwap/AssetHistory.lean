/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetTrace

/-!
Reconcile full asset amounts across public calls. Keep every occurrence in a
committed batch, even if it is identical to another operation. A failed batch
contributes nothing, including any admitted prefix. As in AssetTrace, this
model assumes the projected plans cover actual calls and the host supplies
the correct admission decisions and atomic ledger semantics.
-/
namespace SoraSwap.AssetHistory
open AssetAccess AssetTrace Ledger
variable {n : Nat}

abbrev Journal (n : Nat) := List (Entry × Ledger.Op n)

def journal (s : State n) : List (Invocation n) → Journal n
  | [] => []
  | x :: rest =>
    match run x.auth s x.ops with
    | none => journal s rest
    | some u => x.ops.map (x.entry, ·) ++ journal u rest

def total (a : Asset) (metric : Action n → Nat) (log : Journal n) :=
  (log.map fun row => if row.2.asset = a then metric row.2.action else 0).sum

def registrations : Action n → Nat
  | .registerOnce => 1
  | _ => 0

def mints : Action n → Nat
  | .mint .. => 1
  | _ => 0

def canRegister : Policy → Nat
  | .absent => 1
  | _ => 0

def canIssueOnce : Policy → Nat
  | .absent | .once => 1
  | _ => 0

/-- Successful issuance of a once-mintable asset consumes the right to
    issue even if all its units are burned later. A previously unlimited
    asset has no numerical restriction on its count of mints here. -/
structure Reconciled (a : Asset) (s t : State n) (log : Journal n) : Prop where
  wallets : ∀ i, t.balance a i + total a (Ledger.debit i) log =
    s.balance a i + total a (Ledger.credit i) log
  supply : t.supply a + total a destroyed log = s.supply a + total a issued log
  registration : canRegister (t.policy a) + total a registrations log = canRegister (s.policy a)
  unlimited : t.policy a = .unlimited ↔ s.policy a = .unlimited
  issuance : s.policy a ≠ .unlimited →
    canIssueOnce (t.policy a) + total a mints log = canIssueOnce (s.policy a)

variable {a : Asset} {s t u : State n} {left right : Journal n}
  {auth : Admit n} {ops : List (Ledger.Op n)} {entries : List Entry} {xs : List (Invocation n)}

theorem empty (s : State n) (a : Asset) : Reconciled a s s [] := by
  constructor <;> simp [total]

theorem append (first : Reconciled a s u left) (last : Reconciled a u t right) :
    Reconciled a s t (left ++ right) := by
  have sum (f : Action n → Nat) : total a f (left ++ right) = total a f left + total a f right := by
    simp [total, List.sum_append]
  constructor
  · intro i
    rw [sum, sum]
    have := first.wallets i
    have := last.wallets i
    omega
  · rw [sum, sum]
    have := first.supply
    have := last.supply
    omega
  · rw [sum]
    have := first.registration
    have := last.registration
    omega
  · exact last.unlimited.trans first.unlimited
  · intro restricted
    rw [sum]
    have := first.issuance restricted
    have := last.issuance (mt first.unlimited.mp restricted)
    omega

theorem single (e : Entry) {o : Ledger.Op n} (ok : step auth s o = some t) :
    Reconciled a s t [(e,o)] := by
  by_cases same : o.asset = a
  · subst a
    obtain ⟨_, balance, supply⟩ := exact_step ok
    have rule : allowed s o.asset o.action = true := by
      unfold step at ok
      split at ok
      · rename_i checks
        exact (Bool.and_eq_true_iff.mp checks).2
      · contradiction
    have next : t.policy o.asset = nextPolicy (s.policy o.asset) o.action := by
      unfold step at ok
      split at ok
      · cases ok
        change (if o.asset = o.asset then nextPolicy (s.policy o.asset) o.action else _) = _
        simp
      · contradiction
    refine ⟨fun i => by simpa [total] using (balance i).2, by simpa [total] using supply, ?_, ?_, ?_⟩
    all_goals
      rw [next]
      cases h : o.action <;> cases k : s.policy o.asset <;>
        simp [h, k, allowed, total, nextPolicy, canIssueOnce, canRegister, registrations, mints] at rule ⊢
  · obtain ⟨policy, supply, balance⟩ := Ledger.frame ok a (Ne.symm same)
    constructor <;> simp [total, same, policy, supply, balance]

theorem batch (e : Entry) (ok : run auth s ops = some t) :
    Reconciled a s t (ops.map (e, ·)) := by
  induction ops generalizing s with
  | nil => cases ok; exact empty _ _
  | cons o rest ih =>
    obtain ⟨mid, paid, tail⟩ := Option.bind_eq_some_iff.mp ok
    exact append (single e paid) (ih tail)

theorem history (s : State n) (xs : List (Invocation n)) (a : Asset) :
    Reconciled a s (execute s xs) (journal s xs) := by
  induction xs generalizing s with
  | nil => exact empty _ _
  | cons x rest ih =>
    cases ok : run x.auth s x.ops with
    | none => simpa [execute, commit, journal, ok] using ih s
    | some u => simpa [execute, commit, journal, ok] using append (batch x.entry ok) (ih u)

theorem once (flow : Reconciled a s t left) (fixed : s.policy a ≠ .unlimited) :
    total a registrations left ≤ 1 ∧ total a mints left ≤ 1 ∧
    (s.policy a = .closed → total a mints left = 0) := by
  have reg := flow.registration
  have tokens := flow.issuance fixed
  cases h : s.policy a <;> simp [h, canRegister, canIssueOnce] at reg tokens ⊢ <;> omega

private theorem locate {o : Ledger.Op n} (ok : run auth s ops = some t) (member : o ∈ ops) :
    ∃ l r u v, ops = l ++ o :: r ∧ run auth s l = some u ∧
      step auth u o = some v ∧ run auth v r = some t := by
  induction ops generalizing s with
  | nil => contradiction
  | cons x tail ih =>
    obtain ⟨mid, paid, rest⟩ := Option.bind_eq_some_iff.mp ok
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨[], tail, s, mid, rfl, rfl, paid, rest⟩
    obtain ⟨l, r, u, v, shape, pre, hit, post⟩ := ih rest later
    exact ⟨x :: l,r,u,v, by rw [shape]; rfl, by simp [run, paid, pre], hit, post⟩

theorem recorded (pass : approved entries) (mapped : Mapped entries xs) {e : Entry} {o : Ledger.Op n}
    (member : (e,o) ∈ journal s xs) :
    Attributed entries e o ∧ Event s xs (fun root op => root = e ∧ op = o) := by
  induction xs generalizing s with
  | nil => contradiction
  | cons x tail ih =>
    have next : Mapped entries tail := fun y hy => mapped y (.tail _ hy)
    have later (rest : (e,o) ∈ journal (commit x.auth s x.ops) tail) :
        Attributed entries e o ∧ Event s (x :: tail) (fun root op => root = e ∧ op = o) := by
      obtain ⟨permitted, before, y, after, l, j, r, u, v, final, eq, hit⟩ := ih next rest
      exact ⟨permitted, x :: before, y, after, l, j, r, u, v, final, by simp [eq], hit⟩
    cases ok : run x.auth s x.ops with
    | none =>
      apply later
      simpa [journal, commit, ok] using member
    | some final =>
      simp only [journal, ok, List.mem_append] at member
      rcases member with head | tail
      · obtain ⟨op, found, same⟩ := List.mem_map.mp head
        cases same
        obtain ⟨inBundle, paths⟩ := mapped x (.head _)
        have path := paths o found
        obtain ⟨l, r, u, v, shape, pre, hit, post⟩ := locate ok found
        exact ⟨⟨inBundle, mutating pass inBundle path, (origins_iff _).mpr ⟨_, inBundle, rfl, path⟩,
          approved_iff.mp pass _ inBundle _ path, AssetAccess.supply pass inBundle path⟩,
          [], x, _, l, o, r, u, v, final, rfl, shape, pre, (exact_step hit).1, hit, post, rfl, rfl⟩
      · exact later (by simpa [commit, ok] using tail)

def Exact (entries : List Entry) : Prop :=
  ∀ {n : Nat} (s : State n) (xs : List (Invocation n)), Mapped entries xs →
    (∀ a, Reconciled a s (execute s xs) (journal s xs)) ∧
    ∀ e o, (e,o) ∈ journal s xs → Attributed entries e o ∧
      Event s xs (fun root op => root = e ∧ op = o)

theorem exact_history (pass : approved entries) : Exact entries := by
  intro n s xs mapped
  exact ⟨history s xs, fun _ _ member => recorded pass mapped member⟩

end SoraSwap.AssetHistory
