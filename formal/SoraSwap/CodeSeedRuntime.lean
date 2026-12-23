/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSeedRules

/-! Executor effects under a typed pool reply. Amounts and heights are
representable and the host commits the whole journal atomically.
The prefix and suffix belong to the enclosing sale, when present. -/
namespace SoraSwap.CodeSeedRuntime
open CodePolicy (Loaded)
open CodeSeedRules (seedInput move)
open SeedPosted (Counters Manager State stagePair depositPair order counters)
open Liquidity.Projection (accept)
open CodeImage (File)

structure Output (n : Nat) where
  staged : List (Ledger.Op n)
  totals : Counters
  slot : Nat
  shares : Nat

variable {n : Nat}

def prepare (file : File) (c : Manager n) (s : State n) (sender : Fin n)
    (height u w minted : Nat) : Option (Output n) := do
  let p ← CodeSeedDecode.decode file (seedInput c.paused c.allowedFactory sender u w minted)
  guard (p = .seed)
  let base ← move file c.allowedFactory c.executor c.base u
  let quote ← move file c.allowedFactory c.executor c.quote w
  return ⟨base ++ quote, ⟨s.totals.count + 1,s.totals.base + u,s.totals.quote + w,
    s.totals.shares + minted⟩,height,minted⟩

def payments (c : Manager n) (u w : Nat) (left right : List (Ledger.Op n)) (o : Output n) :=
  left ++ (o.staged ++ (depositPair c u w ++ right))

def execute (file : File) (c : Manager n) (s : State n) (sender : Fin n)
    (height u w : Nat) (left right : List (Ledger.Op n)) (auth : Ledger.Admit n) :
    Option (Output n × Ledger.State n) := do
  let m ← accept (order c u w) s.base.reserve s.quote.reserve s.base.total
  let o ← prepare file c s sender height u w m.minted
  let after ← Ledger.run auth s.ledger (payments c u w left right o)
  return (o,after)

def atomic (s : State n) (r : Option (Output n × Ledger.State n)) :=
  match r with
  | none => (s.ledger,s.totals,s.slot,none)
  | some (o,l) => (l,o.totals,o.slot,some o.shares)

def receipt (c : Manager n) (s : State n) (h u w : Nat) (m : Liquidity.Terms) : Output n :=
  ⟨stagePair c u w,counters s (order c u w) m,h,m.minted⟩

variable {x : Loaded} (h : CodeSeedImage.Checked x) {c : Manager n} {s : State n}
    {sender : Fin n} {height u w : Nat} {m : Liquidity.Terms}
    {left right : List (Ledger.Op n)} {auth : Ledger.Admit n}

include h

theorem staged (binding : SeedPosted.enabled c) (s : State n)
    (height u w : Nat) (m : Liquidity.Terms) (sender : Fin n) :
    prepare x.file c s sender height u w m.minted =
      if sender = c.factory.account ∧ 0 < u ∧ 0 < w ∧ 0 < m.minted then
        some (receipt c s height u w m) else none := by
  simp only [prepare,CodeSeedRules.recognized h,binding.1,binding.2.1,true_and]
  split
  · simp [guard,CodeSeedRules.moved h,c.first.symm]; rfl
  · rfl

theorem executed (binding : SeedPosted.enabled c)
    (ok : accept (order c u w) s.base.reserve s.quote.reserve s.base.total = some m)
    (height : Nat) (sender : Fin n) (left right : List (Ledger.Op n)) (auth : Ledger.Admit n) :
    execute x.file c s sender height u w left right auth =
      if sender = c.factory.account ∧ 0 < u ∧ 0 < w then
        (Ledger.run auth s.ledger (left ++ (stagePair c u w ++
          (depositPair c u w ++ right)))).map fun l => (receipt c s height u w m,l)
      else none := by
  simp only [execute,ok,Option.bind_eq_bind,Option.bind_some,staged h binding,
    (Liquidity.admission ok).positive,and_true]
  split
  · simp [payments,receipt,Option.map_eq_bind,Function.comp_def]
  · rfl

theorem refused (binding : SeedPosted.enabled c)
    (bad : sender ≠ c.factory.account ∨ u = 0 ∨ w = 0)
    (height : Nat) (left right : List (Ledger.Op n)) (auth : Ledger.Admit n) :
    execute x.file c s sender height u w left right auth = none := by
  cases ok : accept (order c u w) s.base.reserve s.quote.reserve s.base.total with
  | none => simp [execute,ok]
  | some m =>
    rw [executed h binding ok]
    split
    · grind
    · rfl

theorem rollback (binding : SeedPosted.enabled c)
    (fail : Ledger.run auth s.ledger (left ++ (stagePair c u w ++ (depositPair c u w ++ right))) = none)
    (sender : Fin n) (height : Nat) :
    atomic s (execute x.file c s sender height u w left right auth) =
      (s.ledger,s.totals,s.slot,none) := by
  cases ok : accept (order c u w) s.base.reserve s.quote.reserve s.base.total with
  | none => simp [atomic,execute,ok]
  | some m => simp [executed h binding ok,fail,atomic]

end SoraSwap.CodeSeedRuntime
