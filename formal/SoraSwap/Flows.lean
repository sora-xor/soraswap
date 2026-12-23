import SoraSwap.Ledger
import SoraSwap.Pricing

/-! Principal effects of a successful full-fill nested route and a token launch.
    A route uses the bound pool, the router as the nested authority, and the
    ordered transfer trace below. The launch starts with a fresh definition.
    The arguments are quantities already accepted at the respective scales. -/
namespace SoraSwap.Flows
open Ledger

variable {n : Nat} {auth : Admit n} {s t : State n}

private theorem uncons {o : Op n} {ops : List (Op n)}
    (h : run auth s (o :: ops) = some t) :
    ∃ u, step auth s o = some u ∧ run auth u ops = some t := by
  cases e : step auth s o with
  | none => simp [run, e] at h
  | some u => exact ⟨u, rfl, by simpa [run, e] using h⟩

private theorem last {o : Op n} (h : run auth s [o] = some t) : step auth s o = some t := by
  obtain ⟨u, first, tail⟩ := uncons h
  simp [run] at tail
  exact tail ▸ first

def route (input output : Asset) (user router vault : Fin n) (q paid : Nat) : List (Op n) :=
  [⟨input, .transfer user router q⟩, ⟨input, .transfer router vault q⟩,
   ⟨output, .transfer vault router paid⟩, ⟨output, .transfer router user paid⟩]

/-- A pair of movements through an intermediate account has the net effect
    of direct payment, even if the intermediate already held principal. -/
private theorem through {a : Asset} {x via y : Fin n} {q : Nat} {u : State n}
    (h : step auth s ⟨a, .transfer x via q⟩ = some u)
    (k : step auth u ⟨a, .transfer via y q⟩ = some t) (i : Fin n) :
    t.balance a i + (if i = x then q else 0) = s.balance a i + (if i = y then q else 0) := by
  have e := ((exact_step h).2.1 i).2
  have f := ((exact_step k).2.1 i).2
  simp only [debit, credit] at e f
  omega

theorem route_balances {a b : Asset} {x r v : Fin n} {q p : Nat} (diff : a ≠ b)
    (h : run auth s (route a b x r v q p) = some t) :
    (∀ i, t.balance a i + (if i = x then q else 0) =
      s.balance a i + (if i = v then q else 0)) ∧
    (∀ i, t.balance b i + (if i = v then p else 0) =
      s.balance b i + (if i = x then p else 0)) ∧
    (∀ other, other ≠ a → other ≠ b → t.balance other = s.balance other) := by
  obtain ⟨_, e₁, rest⟩ := uncons h
  obtain ⟨_, e₂, rest⟩ := uncons rest
  obtain ⟨_, e₃, rest⟩ := uncons rest
  have e₄ := last rest
  refine ⟨fun i => ?_, fun i => ?_, fun c ca cb => ?_⟩
  · rw [(frame e₄ a diff).2.2, (frame e₃ a diff).2.2]
    exact through e₁ e₂ i
  · have eq := through e₃ e₄ i
    rwa [(frame e₂ b diff.symm).2.2, (frame e₁ b diff.symm).2.2] at eq
  · rw [(frame e₄ c cb).2.2, (frame e₃ c cb).2.2, (frame e₂ c ca).2.2, (frame e₁ c ca).2.2]

theorem router_flat {a b : Asset} {x r v : Fin n} {q p : Nat}
    (diff : a ≠ b) (rx : r ≠ x) (rv : r ≠ v)
    (h : run auth s (route a b x r v q p) = some t) :
    ∀ c, t.balance c r = s.balance c r := by
  obtain ⟨hin, hout, other⟩ := route_balances diff h
  intro c
  by_cases ca : c = a
  · simpa [ca, rx, rv] using hin r
  by_cases cb : c = b
  · simpa [cb, rx, rv] using hout r
  rw [other c ca cb]

def launch (a : Asset) (factory treasury : Fin n) (supply claim seed : Nat) : List (Op n) :=
  [⟨a, .registerOnce⟩, ⟨a, .mint factory supply⟩] ++
    if claim + seed < supply then [⟨a, .transfer factory treasury (supply - claim - seed)⟩] else []

theorem launch_allocation {a : Asset} {factory treasury : Fin n} {supply claim seed : Nat}
    (sep : factory ≠ treasury) (cap : claim + seed ≤ supply)
    (fresh : ∀ i, s.balance a i = 0) (zero : s.supply a = 0)
    (h : run auth s (launch a factory treasury supply claim seed) = some t) :
    t.supply a = supply ∧ t.balance a factory = claim + seed ∧
    t.balance a treasury = supply - claim - seed ∧ t.policy a = .closed := by
  unfold launch at h
  obtain ⟨u, reg, rest⟩ := uncons h
  obtain ⟨w, mint, tail⟩ := uncons rest
  have policy := once_consumed (registered reg) mint
  have a₁ := ((exact_step reg).2.1 factory).2
  have a₂ := ((exact_step mint).2.1 factory).2
  have b₁ := ((exact_step reg).2.1 treasury).2
  have b₂ := ((exact_step mint).2.1 treasury).2
  have c₁ := (exact_step reg).2.2
  have c₂ := (exact_step mint).2.2
  simp [debit, credit, destroyed, issued, fresh, zero, sep.symm] at a₁ a₂ b₁ b₂ c₁ c₂
  split at tail
  · have tr := last tail
    have af := ((exact_step tr).2.1 factory).2
    have bt := ((exact_step tr).2.1 treasury).2
    have cs := (exact_step tr).2.2
    simp [debit, credit, destroyed, issued, sep, sep.symm] at af bt cs
    refine ⟨by omega, by omega, by omega, (transfer_policy tr).trans policy⟩
  · simp [run] at tail
    subst t
    exact ⟨by omega, by omega, by omega, policy⟩

end SoraSwap.Flows
