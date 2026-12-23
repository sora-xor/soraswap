# SPDX-License-Identifier: Apache-2.0
"""Offline kernel fixture for a signed cover funding debit and a later disclosure."""
from pathlib import Path
import subprocess
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]

FIXTURE = """
import SoraSwap.SignedBudget
import SoraSwap.BrowserFunding
namespace TimedFixture
open SoraSwap SoraSwap.TimedHistory
open BrowserExample (delivery)
open BrowserFunding (funding accepted)
open SignedFunding (start output unit config)
open SignedHistory (Call Row Routed)
open AssetAccess (Entry)

def users : SignerTimeline.Population :=
  ⟨SignedExample.blake,fun _ => SignedExample.sk,fun _ => SignedExample.pk,
    fun _ => SignedExample.sha,fun _ => BodyCodec.encode,fun _ => BodyCodec.decode⟩
def alice : Signer := ⟨0,"alice",SignedFunding.channel.resolve⟩
def root : Entry := ⟨SignedFunding.root,true,.assetOps,.write .transfer⟩
def release : SignerTimeline.Event users := .send 0 (.browser delivery)
def deny : Ledger.Admit 2 := fun _ _ => false
def refused := SignedFunding.packet root accepted config deny 0 unit
def pay := funding root
abbrev Action := Step users 2
def early : List Action := [.observe release,.invoke refused]
def timeline : List Action :=
  [.observe release,.invoke refused,.invoke pay,.observe (.exposeKey 0),.invoke pay]
def payment : Row 2 := ⟨some accepted,root,⟨7,.transfer 0 1 unit⟩⟩

-- The requested call is already signed when the first invocation is refused.
theorem route {es : List (SignerTimeline.Event users)} (mem : release ∈ es) :
    Routed (channel alice es) root accepted := by
  have ok := BrowserFunding.routed (e := root) rfl
  exact ⟨ok.1,(SignerTimeline.request es 0 accepted).mpr
    (.inr ⟨.browser delivery,mem,rfl⟩),ok.2.2⟩

private theorem positions {l r : List Action} {x : Call 2}
    (split : timeline = l ++ .invoke x :: r) :
    (l = [.observe release] ∧ x = refused) ∨ (l = early ∧ x = pay) ∨
    (l = early ++ [.invoke pay,.observe (.exposeKey 0)] ∧ x = pay) := by
  simp [timeline,List.cons_eq_append_iff] at split
  rcases split with ⟨_,rfl,⟨rfl,rfl,_⟩ | ⟨_,rfl,⟨rfl,rfl,_⟩ | ⟨_,rfl,_,rfl,rfl,rfl,_⟩⟩⟩ <;>
    simp [early]

theorem valid : Timed alice timeline := by
  intro l x r split req tag
  rcases positions split with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    obtain rfl := Option.some.inj (show some accepted = some req from tag) <;>
    exact route List.mem_cons_self

theorem mapped : AssetTrace.Mapped [root] ((calls timeline).map Call.inv) := by
  intro x mem
  change x ∈ [refused.inv,pay.inv,pay.inv] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl <;> exact ⟨List.mem_cons_self, fun op seen => by
    obtain rfl := List.mem_singleton.mp seen
    exact .here _⟩

theorem unposted :
    Ledger.run deny start refused.inv.ops = none ∧
    Ledger.run pay.inv.auth output pay.inv.ops = none ∧
    ledger start timeline = output ∧ journal start timeline = [payment] :=
  ⟨rfl,rfl,rfl,rfl⟩

open CoverExecution.Projection (initial execute)
example (k : CoverExecution.Controls 2) :
    execute config k deny (initial start) 0 3 (.fund unit) = none ∧
    execute config k SignedFunding.allow (initial start) 0 3 (.fund unit) =
      some {initial start with ledger := ledger start timeline} ∧
    execute config k SignedFunding.allow (initial output) 0 3 (.fund unit) = none :=
  ⟨rfl,SignedFunding.funded k,rfl⟩

-- Even when arbitrary calls follow, the refused invocation has no ledger
-- effect and contributes no tagged row.
example (later : List Action) :
    ledger start (early ++ later) = ledger start (.observe release :: later) ∧
    journal start (early ++ later) = journal start (.observe release :: later) :=
  rollback (l := [.observe release]) (x := refused) (r := later) unposted.1

-- The final channel alone accepts this tag. Its first release and the
-- exposure both occur too late for the invocation's own cutoff.
def tooLate : List Action := [.invoke pay, .observe release, .observe (.exposeKey 0)]
example : SignedHistory.Tagged (channel alice (events tooLate)) (calls tooLate) ∧
    ¬ Timed alice tooLate := by
  refine ⟨SignedFunding.labels (route (es := events tooLate) List.mem_cons_self),?_⟩
  intro timed
  have used := (timed [] pay _ rfl accepted rfl).2.1
  have seen := (SignerTimeline.request ([] : List (SignerTimeline.Event users)) 0 accepted).mp used
  simp at seen

example : BrowserFunding.Details root := by
  have accounting := checked (entries := [root]) (by decide) alice start timeline mapped valid
  have drop : (ledger start timeline).balance 7 0 +
      SignedHistory.amount false true 7 0 (journal start timeline) < start.balance 7 0 :=
    BrowserFunding.debit root
  obtain ⟨before,row,after,prior,req,eq,posted,tag,_,_,_,cause⟩ := accounting.2.2 7 0 drop
  obtain ⟨x,later,z,split,ok⟩ := posted.committed
  have atPayment : prior = early := by
    rcases positions split with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · cases unposted.1.symm.trans ok
    · rfl
    · cases unposted.2.1.symm.trans ok
  subst prior
  rw [unposted.2.2.2] at eq
  have same : row = payment := List.mem_singleton.mp (by rw [eq]; simp)
  subst row
  obtain rfl := Option.some.inj (show some accepted = some req from tag)
  obtain ⟨_,l,event,r,_,records,_,_,_,why,_⟩ := cause
  change [release] = l ++ event :: r at records
  have seen : event = release := List.mem_singleton.mp (by rw [records]; simp)
  subst event
  have safe : ¬ (channel alice [release]).world.exposedKey alice.key := by
    change SignerTimeline.Event.exposeKey 0 ∉ [release]
    simp [release]
  have fromDelivery := ((why.resolve_left safe).resolve_left BrowserFunding.no_collision).resolve_left
    BrowserFunding.only_browser
  exact BrowserFunding.details fromDelivery
open SignedBudget (charges released Reuse Excess ExceptionAt)

-- One unit of principal per signed request in this synthetic example.
def cap (_ : CanonicalRequest.Request) := unit
def one : SignedBudget.Charge := ⟨accepted,unit⟩
def twoUnits : Ledger.State 2 :=
  ⟨start.policy,fun a => 2 * start.supply a,fun a j => 2 * start.balance a j⟩

example : Ledger.Backed twoUnits := by
  intro a
  by_cases eq : a = 7
  · subst a; decide
  · simp [twoUnits,start,eq]; rfl

-- Only the first retry succeeded. Neither refusal consumes an allowance.
example : charges 7 0 start timeline = [one] ∧
    ¬ Excess 7 0 start timeline cap [accepted.val] := ⟨rfl,by unfold Excess; decide⟩

-- With two units available the same two calls both commit. Exposure
-- comes between them. One browser release cannot cover both charges.
example : charges 7 0 twoUnits timeline = [one,one] ∧
    Reuse (users.sha 0) (charges 7 0 twoUnits timeline) ∧
    ExceptionAt 7 0 twoUnits timeline alice cap := by
  have repeated : Reuse (users.sha 0) (charges 7 0 twoUnits timeline) :=
    ⟨[],one,[],one,[],rfl,rfl⟩
  have all : released alice.key timeline ⊆ [accepted.val] := List.Subset.refl _
  have loss : Excess 7 0 twoUnits timeline cap [accepted.val] := by unfold Excess; decide
  exact ⟨rfl,repeated,SignedBudget.excess valid all loss⟩

-- Two transfers within a single call are a single charge for both units.
-- Refusing the second transfer rolls back the first.
def batch : Call 2 := ⟨{pay.inv with ops := pay.inv.ops ++ pay.inv.ops},pay.tag⟩
def bundled : List Action := [.observe release,.invoke batch]
example : charges 7 0 twoUnits bundled = [⟨accepted,2 * unit⟩] ∧
    charges 7 0 start bundled = [] ∧ ledger start bundled = start ∧
    journal start bundled = [] := ⟨rfl,rfl,rfl,rfl⟩
end TimedFixture
"""


class TimedHistory(unittest.TestCase):
    def test_signed_cover_cutoff(self):
        build_lean_modules("SoraSwap.SignedBudget", "SoraSwap.BrowserFunding")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", text=True, input=FIXTURE, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
