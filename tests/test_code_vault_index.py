# SPDX-License-Identifier: Apache-2.0
"""Kernel checks of vault directory and lifecycle transitions on synthetic books."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeVaultLifecycle
open SoraSwap CodeVaultIndex CodeVaultLifecycle
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def cfg : Vault.Config 3 := ⟨10,30,by decide,1,2,true,28⟩
def till : Ledger.State 3 :=
  ⟨fun a => if a = 30 then .unlimited else .closed,
   fun a => if a = 10 then 40 else 0,
   fun a i => if a = 10 ∧ i = 0 then 40 else 0⟩
def grant : Ledger.Admit 3 := fun _ _ => true
def blank : Book 3 4 := ⟨Vault.initial cfg till 7, empty⟩
def cash := commit cfg grant blank 0 (.deposit 30)
def first := commit cfg grant cash 0 (.request 2 10)
def book := commit cfg grant first 0 (.request 0 5)
def mature := {book with state := {book.state with slot := 8}}
def due : Schedule := ⟨true,3,1,8,1,0,0⟩
def scanned := tick mature due
def paid := commit cfg grant scanned.1 0 (.claim 2)

theorem prior : Later cfg blank mature := by
  have h : Later cfg blank book :=
    ((((Later.refl blank).call grant 0 (.deposit 30)).call grant 0 (.request 2 10)).call
      grant 0 (.request 0 5))
  exact h.next (Vault.Step.advance (auth := grant) book.state 8 (by decide +kernel)) rfl

theorem funded : VaultRelease.Valid cfg blank.state := by
  have backed : Ledger.Backed till := by
    intro a
    by_cases h : a = 10 <;> simp [till, h] <;> decide +kernel
  exact VaultRelease.Valid.initial backed rfl 7
"""


class VaultIndexTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeVaultRegistry")

    def test_registration_order_and_binding(self):
        check_bundle("""
import SoraSwap.CodeVaultRegistry
open SoraSwap CodeVaultRegistry
def first : Terms 3 := ⟨10,30,1,0,0,1⟩
def second : Terms 3 := ⟨30,40,2,0,0,0⟩
def one := insert (empty (v := 4)) 0 first
def two := insert one 1 second
theorem reachable : Reachable two :=
  .next (before := one) (.next (before := empty) .initial (id := 0) (terms := first) rfl) (id := 1) (terms := second) rfl
example : Chain two 1 0 := .edge (t := second) (u := first) rfl rfl rfl
example : ¬ Chain two 1 1 := no_cycles reachable 1
example : two.shares 30 = some 0 ∧ two.shares 40 = some 1 ∧
    two.count 10 = 1 ∧ two.count 30 = 1 := by decide +kernel
example : (register two 2 {first with underlying := 40, share := 10}).isNone ∧
    (register two 2 first).isNone ∧ (register two 0 {first with share := 50}).isNone ∧
    (register two 2 {first with share := 50, asynchronous := 2}).isNone ∧
    (register two 2 {first with share := 50, strategy := -1}).isNone ∧
    (register two 2 {first with share := 50}).isSome := by decide +kernel
""", ROOT / "formal")

    def test_append_burn_payment_and_replay(self):
        check_bundle(MODEL + """
example : book.index.next = 3 ∧ book.index.byIndex 0 = none ∧
    book.index.byIndex 1 = some 2 ∧ book.index.byIndex 2 = some 0 ∧
    book.index.byIndex 3 = none ∧ book.state.pending = 15 ∧
    book.state.ledger.balance 30 0 = 15 := by decide +kernel
example : first.state.request 2 = some ⟨0,10,8⟩ := rfl
example : Valid paid.index paid.state ∧ VaultRelease.Valid cfg paid.state :=
  ((later prior due).call grant 0 (.claim 2)).sound (initial_valid cfg till 7) funded
example : paid.state.ledger.balance 10 0 = 20 ∧ paid.state.ledger.balance 10 1 = 20 ∧
    paid.state.pending = 5 ∧ paid.state.status 2 = .paid ∧
    paid.index.next = 3 ∧ paid.index.byIndex 1 = some 2 := by decide +kernel
example (auth : Ledger.Admit 3) (a : Fin 3) :
    execute cfg auth paid a (.request 2 1) = none ∧ commit cfg auth paid a (.request 2 1) = paid :=
  occupied (i := 1) (((later prior due).call grant 0 (.claim 2)).valid
    (initial_valid cfg till 7)) rfl cfg auth a 1
example (auth : Ledger.Admit 3) (a : Fin 3) :
    execute cfg auth paid a (.claim 2) = none ∧ commit cfg auth paid a (.claim 2) = paid :=
  no_replay (funded.later (later prior due).accounted) (a := 0) (auth := grant)
    (e := .claim 0 2 10) (by rfl) (.refl paid) auth a
""", ROOT / "formal")

    def test_atomic_refusals_and_configuration(self):
        check_bundle(MODEL + """
def noShare : Ledger.Admit 3 := fun _ op => op.asset != 30
example : commit cfg noShare blank 0 (.deposit 30) = blank := rfl
example : commit cfg noShare book 0 (.request 1 1) = book := rfl
example : commit cfg grant book 0 (.request 1 16) = book := rfl
example : commit cfg grant book 0 (.claim 2) = book := rfl
example : commit cfg grant mature 1 (.claim 2) = mature := rfl
example : configure due 7 0 1 1 = none ∧ configure due 7 (-1) 16 0 = none ∧
    configure due 7 1 17 0 = none ∧ configure due 7 1 0 1 = none ∧
    configure due 7 1 2 2 = none ∧ configure due 7 0 16 0 = some ⟨false,0,16,7,1,0,0⟩ ∧
    configure scanned.2 9 2 16 1 = some ⟨true,2,16,11,2,8,1⟩ := by decide +kernel
example : tick book due = (book,due) := rfl
example : tick mature initial = (mature,initial) := rfl
example : (tick blank {due with nextSlot := 0}).2 = ⟨true,3,1,10,1,7,0⟩ := rfl
""", ROOT / "formal")

    def test_scan_budget_and_inclusive_maturity(self):
        check_bundle(MODEL + """
example : scanned.2 = ⟨true,3,1,11,2,8,1⟩ ∧ scanned.1.state.status 2 = .ready ∧
    scanned.1.state.status 0 = .waiting ∧ scanned.1.state.pending = 15 := by decide +kernel
example : (tick book {due with nextSlot := 0}).1.state.status 2 = .waiting := rfl
example : (tick paid {due with maxItems := 16}).1.state.status 2 = .paid := rfl
example : (tick paid {due with maxItems := 16}).2 = ⟨true,3,16,11,1,8,2⟩ := rfl
example : (tick mature {due with cursor := 2, maxItems := 16}).2 = ⟨true,3,16,11,1,8,1⟩ := rfl
example : slots 30 {due with cursor := 0, maxItems := 19} =
    [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] := by decide +kernel
example : slots 3 {due with cursor := 3} = [1] ∧
    slots 3 {due with cursor := 5} = [1] := by decide +kernel
example : names mature.index due = [2] := rfl
example : (names mature.index due).Nodup := (listed (prior.valid (initial_valid cfg till 7)) due).1
""", ROOT / "formal")

    def test_unread_owner_amount_and_balances(self):
        check_bundle(MODEL + """
def changed (l : Ledger.State 3) (a : Fin 3) (q : Nat) : Book 3 4 :=
  ⟨{mature.state with
    ledger := l, request := fun i => if i = 2 then some ⟨a,q,8⟩ else none,
    status := fun i => if i = 2 then .waiting else .paid},
   ⟨3,fun i => if i = 1 then some 2 else none⟩⟩
example (l : Ledger.State 3) (a : Fin 3) (q : Nat) :
    scanned.2 = (tick (changed l a q) due).2 ∧
    scanned.1.state.status 2 = (tick (changed l a q) due).1.state.status 2 := by
  have same : SameReads mature (changed l a q) due := by
    refine ⟨rfl,rfl,?_,?_,?_⟩
    · intro i hit
      rw [show slots mature.index.next due = [1] by rfl, List.mem_singleton] at hit
      subst i; rfl
    · intro i hit
      rw [show names mature.index due = [2] by rfl, List.mem_singleton] at hit
      subst i; rfl
    · intro i hit _
      rw [show names mature.index due = [2] by rfl, List.mem_singleton] at hit
      subst i; rfl
  exact ⟨(CodeVaultLifecycle.independent same).1,
    (CodeVaultLifecycle.independent same).2.1 2 (by decide +kernel)⟩
""", ROOT / "formal")

    def test_interleaved_vaults_and_shared_backing_asset(self):
        check_bundle("""
import SoraSwap.CodeVaultDirectory
open SoraSwap CodeVaultDirectory
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def cfg (k : Fin 2) : Vault.Config 3 :=
  if k = 0 then ⟨10,30,by decide,1,2,true,28⟩ else ⟨10,31,by decide,2,1,true,28⟩
def till : Ledger.State 3 :=
  ⟨fun _ => .unlimited, fun a => if a = 10 then 40 else 0,
   fun a i => if a = 10 ∧ i = 0 then 40 else 0⟩
def grant : Ledger.Admit 3 := fun _ _ => true
def start : Directory 3 4 2 := initial cfg till 7
def Safe (d : Directory 3 4 2) := Valid d ∧ ∀ j, VaultRelease.Valid (cfg j) (project d j)
theorem base : Safe start := by
  have backed : Ledger.Backed till := by
    intro a
    by_cases h : a = 10 <;> simp [till, h] <;> decide +kernel
  refine ⟨initial_valid _ _ _,?_⟩
  intro k
  rw [start, initial_project]
  exact VaultRelease.Valid.initial backed (by unfold cfg; split <;> rfl) 7
theorem safe_step {d : Directory 3 4 2} {k : Fin 2} {op : VaultExecution.Call 4}
    (old : Safe d) (safe : ∀ j, j ≠ k → Respects (cfg k) (cfg j) 0 op) :
    Safe (commit cfg grant d k 0 op) :=
  ⟨valid_commit old.1 _ _ _ _ _,accounted old.2 safe grant⟩

def deposits := commit cfg grant (commit cfg grant start 0 0 (.deposit 20)) 1 0 (.deposit 15)
def first := commit cfg grant deposits 0 0 (.request 3 8)
def second := commit cfg grant first 1 0 (.request 1 6)
def third := commit cfg grant second 0 0 (.request 2 2)
def live := {third with slot := 8}
def schedule : CodeVaultLifecycle.Schedule := ⟨true,1,2,8,1,0,0⟩
def pass := tick live schedule
def paid := commit cfg grant pass.1 1 0 (.claim 1)
theorem live_safe : Safe live := by
  have h : Safe third := by
    unfold third second first deposits
    repeat apply safe_step
    · exact base
    all_goals unfold Respects; decide +kernel
  exact advanced h.1 h.2 (by decide +kernel)
theorem scanned : Safe pass.1 :=
  ⟨valid_tick live_safe.1 schedule,tick_accounted live_safe.2 schedule⟩
example : Safe paid := safe_step scanned (by unfold Respects; decide +kernel)
example : live.index.next = 4 ∧ live.index.byIndex 1 = some 3 ∧
    live.index.byIndex 2 = some 1 ∧ live.index.byIndex 3 = some 2 ∧
    binding live 3 = some 0 ∧ binding live 1 = some 1 ∧ binding live 2 = some 0 :=
  by decide +kernel
example : commit cfg grant first 1 0 (.request 3 1) = first := rfl
example : commit cfg grant pass.1 0 0 (.claim 1) = pass.1 := rfl
example : (project pass.1 0).request 1 = none := rfl
example : pass.2 = ⟨true,1,2,9,3,8,2⟩ ∧ (project pass.1 0).status 3 = .ready ∧
    (project pass.1 1).status 1 = .ready ∧ (project pass.1 0).status 2 = .waiting ∧
    (project pass.1 0).status 1 = .waiting := by decide +kernel
example : paid.ledger.balance 10 0 = 11 ∧ paid.ledger.balance 10 1 = 20 ∧
    paid.ledger.balance 10 2 = 9 ∧ (project paid 0).pending = 10 ∧
    (project paid 1).pending = 0 ∧ paid.status 1 = .paid := by decide +kernel
example : commit cfg grant paid 0 0 (.request 1 1) = paid := rfl
example : commit cfg grant paid 1 0 (.claim 1) = paid := rfl
def lastPass := tick {paid with slot := 9} pass.2
example : lastPass.1.status 2 = .ready ∧ lastPass.1.status 1 = .paid ∧
    lastPass.2.lastProcessed = 1 ∧ lastPass.2.cursor = 1 := by decide +kernel
example (auth : Ledger.Admit 3) (target : Fin 2) (actor : Fin 3) (q : Nat) :
    execute cfg auth lastPass.1 target actor (.claim 1) = none ∧
    execute cfg auth lastPass.1 target actor (.request 1 q) = none := by
  have sent : execute cfg grant pass.1 1 0 (.claim 1) = some (.claim 0 1 6,paid) := rfl
  have later : Later cfg paid lastPass.1 :=
    ((Later.refl paid).advance 9 (by decide +kernel)).scan pass.2
  exact finality scanned.1 sent later auth target actor q
-- Granting a deposit from another vault's funded custody violates the premise.
example : ¬Respects (cfg 0) (cfg 1) 2 (.deposit (m := 4) 1) := by unfold Respects; decide +kernel
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
