# SPDX-License-Identifier: Apache-2.0
"""Lean regressions for prefix-dependent authorization at a deferred router."""
from pathlib import Path
import subprocess
import unittest

from lean_test_support import build_lean_modules
from test_twamm_online import EXAMPLES as MARKET

ROOT = Path(__file__).resolve().parents[1]

EXAMPLES = "import SoraSwap.TwammDispatch\n" + MARKET + """
namespace SyntheticDispatch
open SoraSwap SyntheticReplay TwammDispatch
open TwammExample (auth u)
open TwammReplay (Call)

def allow : TwammOnline.Gate 5 := fun _ _ => true
def req := full.map Prod.fst
def oneRoute : Policy 5 := fun es ops c =>
  !(es == prior && ops.length == 4 && c == finalCall)

example : firstDenial (host auth) oneRoute [] full = some (prior,finalCall) := rfl
example : admit (host auth) oneRoute [] finalCall = true := rfl
example : oneRoute prior [] finalCall = true := rfl
example : dispatch (host auth) allow oneRoute [] start req =
    (prior ++ [(finalCall,none)],none) := rfl
def rejected := tick (host auth) allow oneRoute book 1 9 side start
example : rejected.status = .childFailure ∧ rejected.entries = prior ++ [(finalCall,none)] ∧
    rejected.published = TwammOnline.before start book 9 := ⟨rfl,rfl,rfl⟩

-- Dropping the config reply changes the admission decision.
example : (dispatch (host auth) allow oneRoute [] start req.tail).1 = full.tail := rfl
-- A later call cannot have been attempted if the earlier quote was denied.
def stopQuote : Policy 5 := fun _ ops c =>
  !(ops.length == 4 && c == Call.quote false (100*u) 0)
example : dispatch (host auth) allow stopQuote [] start (req ++ req) =
    (prior.take 3 ++ [(.quote false (100*u) 0,none)],none) := rfl
-- Changing only the route minimum forces a fresh execution.
example : dispatch (host auth) allow pass [] start
    (prior.map Prod.fst ++ [.route false (100*u) (100*u)]) =
      (prior ++ [(.route false (100*u) (100*u),none)],none) := rfl

def ok := tick (host auth) allow pass book 1 9 side start
example : ok.status = .committed ∧ ok.entries = full ∧ ok.published.pool.ledger = last :=
  ⟨rfl,rfl,rfl⟩
example : permitted (host auth) pass [] ok.entries :=
  (success (show ok.status = .committed from rfl)).2.1

def refuse : Ledger.Admit 5 := fun _ _ => false
def unpaid := tick (host refuse) allow pass book 1 9 side start
example : unpaid.status = .settlementFailure ∧ unpaid.entries = full ∧
    unpaid.published = TwammOnline.before start book 9 := ⟨rfl,rfl,rfl⟩

example : TwammOnline.Refused rejected.entries :=
  responses (host auth) allow oneRoute book 1 9 side start
example : TwammOnline.Answered unpaid.entries :=
  responses (host refuse) allow pass book 1 9 side start
example : (SyntheticOnline.plan.overlay).ledger = start.ledger :=
  overlay SyntheticOnline.prepared

-- This policy checks every prefix, including the empty one. It permits
-- both trades because no further request follows the eighth transfer.
def bounded : Policy 5 := fun _ ops _ => ops.length < 8
example : SwapHistory.Sound TwammExample.market finish ∧
    ∃ result, TwammCustody.History TwammExample.venue unhook result finish.ledger ∧
      TwammCustody.owed 0 result = 99*u ∧ TwammCustody.owed 1 result = 99*u := by
  have faithful : ∀ p, TwammOnline.prepare (host auth) allow book 1 side start = .ready p →
      TwammOnline.Faithful (host auth) p.reads := by
    intro p eq
    have e := TwammOnline.Attempt.ready.inj (SyntheticOnline.prepared.symm.trans eq)
    rw [← e]
    exact SyntheticOnline.faithful
  have layout : TwammReplay.Layout (host auth) book side
      (TwammTick.Projection.batch (TwammOnline.opening (host auth) book 1) 1) rows := located
  obtain ⟨result,sound,history,assets⟩ := conservation backed TwammExample.bound snap attached
    layout faithful (show (tick (host auth) allow bounded book 1 9 side start).status =
      .committed from rfl)
  have left : 99*u = 0 + TwammCustody.owed 0 result := (assets true).2.2.1
  have right : 99*u = 0 + TwammCustody.owed 1 result := (assets false).2.2.1
  rw [Nat.zero_add] at left right
  exact ⟨sound,result,history,left.symm,right.symm⟩
end SyntheticDispatch
"""


class TwammDispatch(unittest.TestCase):
    def test_conditional_dispatch(self):
        build_lean_modules("SoraSwap.TwammDispatch", "SoraSwap.TwammExample")
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
            cwd=ROOT / "formal", input=EXAMPLES, text=True, capture_output=True,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
