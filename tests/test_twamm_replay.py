# SPDX-License-Identifier: Apache-2.0
"""Kernel examples for two scheduled children sharing the same pool."""
from pathlib import Path
import subprocess
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]

EXAMPLES = """
import SoraSwap.TwammReplay
import SoraSwap.TwammExample

namespace SyntheticReplay
open SoraSwap SoraSwap.TwammReplay SoraSwap.TwammTick.Projection
open TwammExample (auth market venue before pool snapshot funded bound u)

-- Start with the seeded market. Return the original example's deposit
-- and fund a pair of opposite orders from that single owner's balances.
def unhook := Ledger.commit auth before.ledger [⟨0,.transfer 2 3 (200*u)⟩]
def buy : Twamm.Order := ⟨3,100*u,100*u,99*u,1,1,1,1,1⟩
def sell : Twamm.Order := {buy with minimumOut := 98*u}
def first : TwammCustody.Ticket venue :=
  ⟨3,buy,rfl,by decide,0,1,by decide,⟨0,1,0,by constructor <;> decide⟩⟩
def second : TwammCustody.Ticket venue :=
  ⟨3,sell,rfl,by decide,1,0,by decide,⟨0,1,1,by constructor <;> decide⟩⟩
def one := Ledger.commit auth unhook (TwammCustody.fund first)
def start := {before with ledger := Ledger.commit auth one (TwammCustody.fund second)}
def rows : TwammCustody.Book venue :=
  [(second,Twamm.initial sell),(first,Twamm.initial buy)]

theorem attached : TwammCustody.History venue unhook rows start.ledger :=
  .schedule (auth := auth) (before := one) second (.schedule (auth := auth) first .empty rfl) rfl

-- The kernel evaluates whether the operation succeeds.
theorem ran {l : Ledger.State 5} {op : Ledger.Op 5}
    (ok : (Ledger.step auth l op).isSome = true) :
    Ledger.step auth l op = some (Ledger.commit auth l [op]) := by
  cases e : Ledger.step auth l op <;> simp_all [Ledger.commit,Ledger.run]

theorem backed : SwapHistory.Sound market start := by
  have paid : Ledger.step auth before.ledger ⟨0,.transfer 2 3 (200*u)⟩ = some unhook :=
    ran (by decide +kernel)
  have h : SwapHistory.History market before {before with ledger := unhook} :=
    .outside (x := 2) (y := 3) (q := 200*u) true .first (by decide) (by decide) paid
  have k : SwapHistory.History market before {before with ledger := one} :=
    .outside (a := {before with ledger := unhook}) (x := 3) (y := 2) (q := 100*u) true h (by decide) (by decide) rfl
  have f : SwapHistory.History market before start :=
    .outside (a := {before with ledger := one}) (x := 3) (y := 2) (q := 100*u) false k (by decide) (by decide) rfl
  exact (SwapHistory.preserved funded f).1

def placed : List (TwammSlots.Projection.Action × Bool) := [(.place 7 3,true),(.place 8 3,true)]
def slots := TwammSlots.Projection.run TwammSlots.Projection.empty placed
def side (i : Nat) := i == 7
def order (i : Nat) := if side i then buy else sell
def book : Book :=
  ⟨true,false,true,0,1,1,2,2,TwammSlots.Projection.lookup slots,
    order,fun i => Twamm.initial (order i),fun _ => 1,true,fun _ => 99*u⟩
def snap : TwammTick.Snapshot book :=
  ⟨slots,TwammSlots.reachable placed,rfl,rfl,fun _ _ => rfl,by decide⟩

-- Re-read reserves in both directions. The second view sees 1099 and 901.
def read (a : SwapHistory.State 5) (d : Bool) : Option SwapExecution.Pool :=
  some { pool with
    cfg := {pool.cfg with baseInput := d}
    step := if d then a.cache.back else a.cache.next
    read := fun _ => ⟨10^28,by decide,(a.inventory 0 true).reserve,(a.inventory 0 false).reserve⟩ }
def host (grant : Ledger.Admit 5) : Host 5 :=
  ⟨{market with auth := grant},venue,some true,read,fun _ => 1⟩
def posted := Ledger.commit auth start.ledger (Flows.route 0 1 2 1 0 (100*u) (99*u))
def mid := SwapHistory.swapped start pool (100*u) posted
def back : SwapExecution.Pool :=
  { pool with
    cfg := {pool.cfg with baseInput := false}
    step := mid.cache.next
    read := fun _ => ⟨10^28,by decide,1099*u,901*u⟩}
def last := Ledger.commit auth mid.ledger (Flows.route 1 0 2 1 0 (100*u) (99*u))
def finish := SwapHistory.swapped mid back (100*u) last

theorem front (g : Ledger.Admit 5) : Source (host g) start true pool :=
  ⟨rfl,⟨snapshot.view,snapshot.reserves⟩,rfl,rfl,rfl⟩
theorem reverse (g : Ledger.Admit 5) : Source (host g) mid false back := by
  refine ⟨rfl,⟨⟨rfl,rfl,rfl,rfl,?_⟩,?_⟩,rfl,rfl,rfl⟩
  · intro k price present
    exact snapshot.view.snapshot k price present
  · intro k mem
    have zero : k = 0 := List.mem_singleton.mp mem
    subst k
    exact ⟨rfl,rfl⟩

def prior : List Entry := [(.config,some (.venue true)),
  (.quote true (100*u) 0,some (.amount (99*u))),(.route true (100*u) (99*u),some (.amount (99*u))),
  (.quote false (100*u) 0,some (.amount (99*u)))]
def finalCall := Call.route false (100*u) (98*u)
def full := prior ++ [(finalCall,some (.amount (99*u)))]
theorem observed : Trace (host auth) start full (some finish) :=
  .config rfl (.quote (front auth) rfl (.route (l := posted) (front auth) rfl rfl
    (.quote (reverse auth) rfl (.route (l := last) (reverse auth) rfl rfl .done))))

theorem located : Layout (host auth) book side (batch book 1) rows :=
  .next (h := host auth) (b := book) (side := side) (k := ⟨1,7⟩) (rest := [⟨2,8⟩]) (left := [(second,Twamm.initial sell)]) (right := [])
    first rfl rfl rfl rfl rfl fun s =>
  .next (h := host auth) (b := book) (side := side) (k := ⟨2,8⟩) (rest := []) (left := []) (right := [(first,s)])
    second rfl rfl rfl rfl rfl fun _ => .done

example : calls book 1 side (fun _ => 99*u) = full ∧
    calls book 2 side (fun _ => 99*u) = [] ∧
    calls {book with venue := false} 1 side (fun _ => 99*u) = [(.config,some (.venue false))] :=
  ⟨rfl,rfl,rfl⟩

example : SwapHistory.Sound market finish ∧
    (∃ finalRows, TwammCustody.History venue unhook finalRows finish.ledger) ∧
    finish.ledger.balance 0 2 = 99*u ∧ finish.ledger.balance 1 2 = 99*u ∧
    finish.ledger.balance 0 0 = 1001*u ∧ finish.ledger.balance 1 0 = 1001*u := by
  obtain ⟨⟨finalRows,steps⟩,_⟩ := checked (paid := fun _ => 99*u) located observed
  obtain ⟨poolHistory,tick⟩ := TwammPool.project backed .first bound (fun _ h => h) steps
  exact ⟨(SwapHistory.preserved backed poolHistory).1,
    ⟨finalRows,TwammTick.history snap (fun _ h => h) attached tick⟩,rfl,rfl,rfl,rfl⟩

-- Only the third transfer of the second route is disallowed.
def deny : Ledger.Admit 5 := fun _ op => !(op.asset == 0 && Ledger.debit 0 op.action > 0)
theorem throughQuote : Trace (host deny) start prior (some mid) :=
  .config rfl (.quote (front deny) rfl (.route (l := posted) (front deny) rfl rfl
    (.quote (reverse deny) rfl .done)))
example (suffix : List Call) :
    let cs := full.map Prod.fst ++ suffix
    replay (host deny) start cs = (prior ++ [(finalCall,none)],none) ∧
    commit (host deny) start cs = start :=
  rollback throughQuote (c := finalCall) rfl suffix

-- An increased minimum alone can also reject a route.
example : dispatch (host auth) mid (.route false (100*u) (100*u)) = none ∧
    dispatch (host auth) mid finalCall = some (finish,.amount (99*u)) := ⟨rfl,rfl⟩

-- A view that would succeed against the opening snapshot fails after the
-- first route, even though the intervening smaller quote was successful.
def large := Call.quote true (950*u) 0
example : (dispatch (host deny) start large).isSome = true := rfl
example (suffix : List Call) :
    let cs := prior.map Prod.fst ++ large :: suffix
    replay (host deny) start cs = (prior ++ [(large,none)],none) ∧
    commit (host deny) start cs = start :=
  rollback throughQuote (c := large) rfl suffix

example {ys : List Entry} {out : Option (SwapHistory.State 5)}
    (t : Trace (host auth) start ys out) (same : ys.map Prod.fst = full.map Prod.fst) :
    ys = full ∧ out = some finish := determined t observed same
end SyntheticReplay
"""


class TwammReplay(unittest.TestCase):
    def test_two_orders_and_rollback(self):
        build_lean_modules("SoraSwap.TwammReplay", "SoraSwap.TwammExample")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=EXAMPLES, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
