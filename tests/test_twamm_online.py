# SPDX-License-Identifier: Apache-2.0
"""Kernel checks using the same funded two-ticket market as the replay proof."""
from pathlib import Path
import subprocess
import unittest

from lean_test_support import build_lean_modules
from test_twamm_replay import EXAMPLES as MARKET

ROOT = Path(__file__).resolve().parents[1]

EXAMPLES = "import SoraSwap.TwammOnline\n" + MARKET + """
namespace SyntheticOnline
open SoraSwap SoraSwap.TwammTick.Projection
open TwammExample (auth market venue pool bound u)
open SyntheticReplay
open TwammOnline

def permit : Gate 5 := fun _ _ => true
def plan : Plan 5 :=
  match prepare (host auth) permit book 1 side start with
  | .ready p => p
  | .stopped _ => ⟨start,fun _ => 0,[],[],[],[]⟩

theorem prepared : prepare (host auth) permit book 1 side start = .ready plan := rfl
theorem settled : Ledger.run auth start.ledger plan.ops = some last := rfl

theorem faithful : Faithful (host auth) plan.reads := by
  intro r mem l
  change r ∈ [⟨start,true,pool⟩,⟨{mid with ledger := start.ledger},false,back⟩] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact ⟨rfl,⟨(front auth).snap.view,(front auth).snap.reserves⟩,rfl,rfl,rfl⟩
  · exact ⟨rfl,⟨(reverse auth).snap.view,(reverse auth).snap.reserves⟩,rfl,rfl,rfl⟩

-- The stale guesses would suppress the venue and both swaps if trusted.
def stale := {book with venue := false, quoted := fun _ => 0}
def paid := run (host auth) permit stale 1 9 side start
example : paid.status = .committed ∧ paid.entries = full ∧
    paid.published.pool = finish ∧ paid.published.counters = (1,3,2) ∧
    (paid.published.rows 7).executedOut = 99*u ∧ (paid.published.rows 8).executedOut = 99*u ∧
    (paid.published.rows 7).status = .finished ∧ (paid.published.rows 8).status = .finished :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

example : TwammReplay.replay (host auth) start (plan.entries.map Prod.fst) = (full,some finish) :=
  TwammOnline.replay prepared faithful settled

example : SwapHistory.Sound market finish ∧
    ∃ result, TwammCustody.History venue unhook result finish.ledger ∧
      TwammCustody.owed 0 result = 99*u ∧ TwammCustody.owed 1 result = 99*u := by
  have located' : TwammReplay.Layout (host auth) book side
      (batch (opening (host auth) book 1) 1) rows := located
  obtain ⟨result,_,sound,history,assets⟩ := TwammOnline.conservation 9 backed bound snap attached
    located' prepared faithful settled
  have base : 99*u = 0 + TwammCustody.owed 0 result := (assets true).2.2.1
  have quote : 99*u = 0 + TwammCustody.owed 1 result := (assets false).2.2.1
  rw [Nat.zero_add] at base quote
  exact ⟨sound,result,history,base.symm,quote.symm⟩

-- Refuse the very first principal movement. Both later child calls
-- nevertheless ran and returned successfully before settlement.
def denyFirst : Ledger.Admit 5 := fun _ op => !(op.asset == 0 && Ledger.debit 2 op.action > 0)
def denied := run (host denyFirst) permit book 1 9 side start
example : denied.status = .settlementFailure ∧ denied.entries = full ∧
    denied.published = TwammOnline.before start book 9 :=
  ⟨rfl,rfl,rfl⟩
example : TwammReplay.dispatch (host denyFirst) start (.route true (100*u) (99*u)) = none := rfl

-- Reject the second route synchronously. Keep its failed call, without
-- publishing the first fill, moving the cursor or replacing the prior count.
def firstOnly : Gate 5 := fun _ c => c != finalCall
def stopped := run (host auth) firstOnly book 1 9 side start
example : stopped.status = .childFailure ∧ stopped.entries = prior ++ [(finalCall,none)] ∧
    stopped.published = TwammOnline.before start book 9 :=
  ⟨rfl,rfl,rfl⟩

-- The original pool can quote 950 base. Its provisional inventory after
-- the first route cannot. The second quote ends this tick before settlement.
def sameSideOrder (i : Nat) : Twamm.Order :=
  if i = 7 then buy else ⟨3,950*u,950*u,1,1,1,1,1,1⟩
def scarce := {book with order := sameSideOrder, state := fun i => Twamm.initial (sameSideOrder i)}
def refused := run (host auth) permit scarce 1 9 (fun _ => true) start
example : (TwammReplay.dispatch (host auth) start large).isSome = true ∧
    refused.status = .childFailure ∧ refused.entries = prior.take 3 ++ [(large,none)] ∧
    refused.published = TwammOnline.before start scarce 9 := ⟨rfl,rfl,rfl,rfl⟩

def closed := run {host auth with config := some false} permit book 1 9 side start
example : closed.status = .committed ∧ closed.entries = [(.config,some (.venue false))] ∧
    closed.published.counters = (1,1,0) ∧ closed.published.pool = start := ⟨rfl,rfl,rfl,rfl⟩

def noConfig := {host auth with config := none}
example : (run noConfig permit book 1 9 side start).status = .childFailure ∧
    (run noConfig permit book 2 9 side start).status = .committed ∧
    (run noConfig permit book 2 9 side start).entries = [] ∧
    (run noConfig permit book 2 9 side start).published.pool = start ∧
    (run noConfig permit book 2 9 side start).published.counters = (2,3,0) ∧
    ((run noConfig permit book 2 9 side start).published.rows 7).suspect = true :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Raise only the first order's threshold. A miss writes a skip, while
-- the next order still uses the pool that preceded that quote.
def missed := {book with order := fun i => if i = 7 then {buy with minimumOut := 100*u} else order i}
def oneFill := run (host auth) permit missed 1 0 side start
example : oneFill.status = .committed ∧ oneFill.published.counters = (1,3,1) ∧
    (oneFill.published.rows 7).skips = 1 ∧ (oneFill.published.rows 7).remaining = 100*u ∧
    (oneFill.published.rows 8).executedOut = 99*u := ⟨rfl,rfl,rfl,rfl,rfl⟩
end SyntheticOnline
"""


class TwammOnline(unittest.TestCase):
    def test_deferred_settlement(self):
        build_lean_modules("SoraSwap.TwammOnline", "SoraSwap.TwammExample")
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
            cwd=ROOT / "formal", input=EXAMPLES, text=True, capture_output=True,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
