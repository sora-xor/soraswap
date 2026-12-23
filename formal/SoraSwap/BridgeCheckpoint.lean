/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeRetirementBatch

/-! Name both books of an indexed payment by its local execution prefix.
This interface is checked in the native and C10 proof environments. -/
namespace SoraSwap.BridgeCheckpoint
open BridgeRetirement (Permit Item Book Retired Trace total)
open Settlement (Registry)
variable {n : Nat} {c : Registry n} {xor : Ledger.Asset} {s t u a b : Book n}
  {p : Permit n} {x : Item n} {ps : List (Permit n)} {xs : List (Item n)} {i : Nat}

structure Position (c : Registry n) (xor : Ledger.Asset) (s : Book n)
    (ps : List (Permit n)) (xs : List (Item n)) (i : Nat)
    (p : Permit n) (x : Item n) (a b : Book n) : Prop where
  pair : (ps.zip xs)[i]? = some (p,x)
  prior : Trace c xor s (ps.take i) (xs.take i) a
  one : Retired c xor a b p x

theorem deterministic (h : Retired c xor s a p x) (g : Retired c xor s b p x) : a = b := by
  have cash := Option.some.inj (h.posted.symm.trans g.posted)
  have marks := h.burns.trans g.burns.symm
  cases a; cases b; congr

theorem terminal (h : Trace c xor s ps xs t) (g : Trace c xor s ps xs u) : t = u := by
  induction h with
  | nil => cases g; rfl
  | more one _ ih =>
    cases g with
    | more other tail => cases deterministic one other; exact ih tail

theorem Position.unique (h : Position c xor s ps xs i p x a b)
    (g : Position c xor s ps xs i p x t u) : a = t ∧ b = u := by
  cases terminal h.prior g.prior
  exact ⟨rfl,deterministic h.one g.one⟩

theorem Position.funds (h : Position c xor s ps xs i p x a b) :
    a.cash.locked p.key = s.cash.locked p.key - total (ps.take i) p.key ∧
    b.cash.locked p.key + BridgeClaims.units p.payout = a.cash.locked p.key := by
  have old := h.prior.cash.2.2.2 p.key
  exact ⟨by omega,by simpa using h.one.debit p.key⟩

theorem locate (h : Trace c xor s ps xs u) (atPair : (ps.zip xs)[i]? = some (p,x)) :
    ∃ a b, Position c xor s ps xs i p x a b := by
  induction h generalizing i with
  | nil => simp at atPair
  | @more s t u q y qs ys one tail ih =>
    cases i with
    | zero =>
      cases Option.some.inj atPair
      exact ⟨s,t,atPair,.nil s,one⟩
    | succ i =>
      obtain ⟨a,b,pos⟩ := ih (i := i) atPair
      exact ⟨a,b,atPair,.more one pos.prior,pos.one⟩

end SoraSwap.BridgeCheckpoint
