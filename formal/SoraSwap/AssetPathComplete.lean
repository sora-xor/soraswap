/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetPathAudit
import SoraSwap.AssetRoutes

/-!
The history audit requires plan membership even for attempted operations.
It tests exact action order only for committed calls, including empty ones.
-/
namespace SoraSwap.AssetPath
open AssetAccess (Entry)
open AssetTrace (Invocation Mapped execute)

variable {n : Nat} {entries : List Entry} {table : List Rule}
  {s t : Ledger.State n} {xs : List (Invocation n)} {x y : Invocation n}

theorem Certified.audit_iff (cert : Certified entries table) :
    audit table s xs = true ↔ Mapped entries xs ∧
      ∀ (a : List (Invocation n)) (x : Invocation n) (b : List (Invocation n)) (t : Ledger.State n),
        xs = a ++ x :: b → Ledger.run x.auth (execute s a) x.ops = some t → Routed table x := by
  constructor
  · intro ok
    exact ⟨cert.mapped ok, fun _ _ _ _ split run => committed ok split run⟩
  · induction xs generalizing s with
    | nil => exact fun _ => rfl
    | cons x xs ih =>
      rintro ⟨mapped,routed⟩
      apply audit_cons.mpr
      constructor
      · cases run : Ledger.run x.auth s x.ops with
        | none =>
          rw [cert.inventory]
          exact mapped x (.head _)
        | some t => exact matches_iff.mpr (routed [] x xs t rfl run)
      · apply ih
        refine ⟨fun y mem => mapped y (.tail x mem),?_⟩
        intro a y b t split run
        exact routed (x :: a) y b t (congrArg (x :: ·) split) run

theorem posted_empty_failure (same : x.entry = y.entry) (empty : x.ops = [])
    (failed : Ledger.run y.auth t y.ops = none) : posted s x = posted t y := by
  simp [posted,same,empty,failed,kinds]

/-- With identical initial states, neither case changes what the rest of
    the history reveals through this projection. -/
theorem views_empty_failure (same : x.entry = y.entry) (empty : x.ops = [])
    (failed : Ledger.run y.auth s y.ops = none) :
    views s (x :: xs) = views s (y :: xs) := by
  rw [views,views,posted_empty_failure same empty failed]
  simp [Ledger.commit,empty,failed,Ledger.run]

namespace DepositExample

/-- Use the generated deposit route and a synthetic plan and ledger.
    This example concerns the order of principal actions only. -/
def entry : Entry :=
  ⟨"vaults.manager.deposit",true,.assetOps,.both (.write .transfer) (.write .mint)⟩

def rules : List Rule := [⟨entry,AssetRoutes.«vaults.manager.deposit»⟩]

theorem certified : Certified [entry] rules := ⟨rfl,by decide +kernel⟩

def opening : Ledger.State 2 where
  policy _ := .unlimited
  supply a := if a = 0 then 1 else 0
  balance a i := if a = 0 ∧ i = 0 then 1 else 0

def payment : Ledger.Op 2 := ⟨0,.transfer 0 1 1⟩
def share : Ledger.Op 2 := ⟨1,.mint 0 1⟩
def deposit : Invocation 2 := ⟨entry,fun _ _ => true,[payment,share]⟩
def denied : Invocation 2 := { deposit with auth := fun _ o => decide (o.asset = 0) }
def empty : Invocation 2 := { deposit with ops := [] }

theorem success :
    ∃ t, Ledger.run deposit.auth opening deposit.ops = some t ∧
      t.balance 0 0 = 0 ∧ t.balance 0 1 = 1 ∧ t.balance 1 0 = 1 ∧
      posted opening deposit = (entry,[.transfer,.mint]) ∧
      audit rules opening [deposit] = true := by
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Refusing the mint unwinds an otherwise successful transfer.
    Retrying from that position can still fund the deposit. -/
theorem rollback :
    (Ledger.run denied.auth opening [payment]).isSome = true ∧
    Ledger.run denied.auth opening denied.ops = none ∧
    Ledger.commit denied.auth opening denied.ops = opening ∧
    views opening [denied,deposit] = [(entry,[]),(entry,[.transfer,.mint])] ∧
    audit rules opening [denied,deposit] = true := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The same released observations need different local audit decisions.
    An empty successful deposit omits its required payment and share. -/
theorem different_decisions :
    Ledger.run empty.auth opening empty.ops = some opening ∧
    views opening [empty,deposit] = views opening [denied,deposit] ∧
    audit rules opening [empty,deposit] = false ∧
    audit rules opening [denied,deposit] = true := by
  exact ⟨rfl,views_empty_failure rfl rfl rollback.2.1,rfl,rollback.2.2.2.2⟩

/-- Both operations belong to the plan, so reversing them fails the audit
    only when they commit. An attempted burn is outside the plan even on
    rollback. -/
theorem attempted_order :
    let reversed := { deposit with ops := [share,payment] }
    let refused := { denied with ops := [share,payment] }
    let extra := { denied with ops := [⟨1,.burn 0 1⟩] }
    (Ledger.run reversed.auth opening reversed.ops).isSome = true ∧
    Ledger.run refused.auth opening refused.ops = none ∧
    Ledger.run extra.auth opening extra.ops = none ∧
    audit rules opening [reversed] = false ∧
    audit rules opening [refused] = true ∧
    audit rules opening [extra] = false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end DepositExample
end SoraSwap.AssetPath
