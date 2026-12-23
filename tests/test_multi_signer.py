# SPDX-License-Identifier: Apache-2.0
"""Kernel checks on one synthetic mixed-signer principal history."""
from pathlib import Path
import subprocess
import unittest

from lean_test_support import build_lean_modules

FORMAL = Path(__file__).resolve().parents[1] / "formal"

PROGRAM = r"""
import SoraSwap.BodyCodec
import SoraSwap.MultiSigner
import SoraSwap.BrowserFunding

namespace MixedExample
open SoraSwap MultiSigner
open AssetAccess (Entry)
open SignedFunding (unit)
open BrowserFunding (accepted)
open SignedBudget (charges released Reuse Alternative)

-- Alice has a synthetic browser delivery. Bob uses the same body codec
-- with a different key for a stake request after a synthetic exposure.
def args := "{\"amount\":1,\"position\":\"beta\"}"
def original : Submission.Fields
  | "authority" => some "bob"
  | "contract_address" => some "fixture-farm"
  | "entrypoint" => some "stake"
  | "payload" => some args
  | _ => none
def fields := Submission.assemble
  ⟨original,SignatureEncoding.encode args.toUTF8.data.toList,"{}","fixture-bob",SignedExample.sig⟩
theorem valid_fields : BodyCodec.Valid fields := by
  apply BodyCodec.valid_submission
  · change BodyCodec.Valid original
    intro k s val
    unfold original at val
    split at val <;> cases val <;> decide
  · change BodyCodec.framed "{}"
    decide

def body := BodyCodec.encode fields
def stakeReq : CanonicalRequest.Accepted :=
  ⟨⟨SignedExample.network.bytes,Submission.post,Submission.callPath,[],body,110,[66]⟩,
    SignedExample.network.size,by decide,by decide⟩
def population : SignerTimeline.Population :=
  ⟨SignedExample.blake,
    fun k => if k = 0 then SignedExample.sk else ⟨List.replicate 32 77,by simp⟩,
    fun k => if k = 0 then SignedExample.pk else ⟨List.replicate 32 88,by simp⟩,
    fun _ => SignedExample.sha,fun _ => BodyCodec.encode,fun _ => BodyCodec.decode⟩
def users : Directory := fun k =>
  if k = 0 then ⟨"alice",SignedFunding.channel.resolve⟩
  else ⟨"bob",fun addr => if addr = "fixture-farm" then some "farms.farm" else none⟩
def cover : Entry := ⟨SignedFunding.root,true,.assetOps,.write .transfer⟩
def farm : Entry := ⟨"farms.farm.stake",true,.assetOps,.write .transfer⟩
def opening : Ledger.State 3 :=
  ⟨fun _ => .closed,fun a => if a == 7 then 3 * unit else 0,
   fun a x => if a == 7 then [2 * unit,unit,0][x.val]?.getD 0 else 0⟩
def aOp : Ledger.Op 3 := ⟨7,.transfer 0 2 unit⟩
def bOp : Ledger.Op 3 := ⟨7,.transfer 1 2 unit⟩
def alice : Call 3 := ⟨⟨cover,fun _ _ => true,[aOp]⟩,some (0,accepted)⟩
def bob : Call 3 := ⟨⟨farm,fun s _ => s.balance 7 2 == unit,[bOp]⟩,some (1,stakeReq)⟩
def refused : Call 3 := {alice with inv := {alice.inv with auth := fun _ _ => false}}
def aRow : Row 3 := ⟨alice.tag,cover,aOp⟩
def bRow : Row 3 := ⟨bob.tag,farm,bOp⟩
def delivery : SignerTimeline.Event population := .send 0 (.browser BrowserExample.delivery)
abbrev Input := Step population 3
def timeline : List Input :=
  [.observe delivery,.invoke refused,.invoke alice,.observe (.exposeKey 1),
   .invoke bob,.invoke alice,.observe (.exposeKey 0)]

theorem routeA {es : List (SignerTimeline.Event population)} (mem : delivery ∈ es) :
    SignedHistory.Routed (TimedHistory.channel (signer users 0) es) cover accepted := by
  have ok := BrowserFunding.routed (e := cover) rfl
  exact ⟨ok.1,(SignerTimeline.request es 0 accepted).mpr
    (.inr ⟨.browser BrowserExample.delivery,mem,rfl⟩),ok.2.2⟩

theorem routeB {es : List (SignerTimeline.Event population)} (mem : .exposeKey 1 ∈ es) :
    SignedHistory.Routed (TimedHistory.channel (signer users 1) es) farm stakeReq := by
  have read : population.fields 1 stakeReq.val.body = fields := by
    simp only [population, stakeReq, body]
    exact BodyCodec.round_trip valid_fields
  refine ⟨rfl,(SignerTimeline.request es 1 stakeReq).mpr (.inl mem),
    SignedExample.sig,"fixture-farm","farms.farm","stake",?_,?_,?_,?_,rfl,rfl⟩
  all_goals
    change population.fields 1 stakeReq.val.body _ = _
    rw [read]
    rfl

theorem valid : Timed users timeline := by
  intro l x r split k req tag
  simp [timeline,List.cons_eq_append_iff] at split
  rcases split with ⟨_,rfl,⟨rfl,rfl,_⟩ | ⟨_,rfl,⟨rfl,rfl,_⟩ |
    ⟨_,rfl,_,rfl,⟨rfl,rfl,_⟩ | ⟨_,rfl,rfl,rfl,_⟩⟩⟩⟩ <;> cases tag
  · exact routeA List.mem_cons_self
  · exact routeA List.mem_cons_self
  · exact routeB (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact routeA List.mem_cons_self

theorem mapped : AssetTrace.Mapped [cover,farm] (invocations timeline) := by
  intro x mem
  change x ∈ [refused.inv,alice.inv,bob.inv,alice.inv] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  all_goals
    refine ⟨?_,fun op seen => ?_⟩
    · first | exact List.mem_cons_self | exact List.mem_cons_of_mem _ List.mem_cons_self
    · obtain rfl := List.mem_singleton.mp seen
      exact .here _

theorem report : Recorded [cover,farm] users opening timeline ∧
    ∀ k, Report [cover,farm] users k opening timeline :=
  checked (entries := [cover,farm]) (by decide +kernel) users opening timeline mapped valid

example : Ledger.Backed opening := by
  intro a
  by_cases h : a = 7
  · subst a
    rfl
  · simp [opening,h,beq_iff_eq]
    rfl

-- Ignoring Alice's invocation would make Bob's state-dependent grant fail.
example : Ledger.run bob.inv.auth opening bob.inv.ops = none ∧
    journal opening timeline = [aRow,bRow,aRow] ∧
    (ledger opening timeline).balance 7 2 = 3 * unit ∧
    outside 0 7 1 (journal opening timeline) = unit ∧
    outside 1 7 0 (journal opening timeline) = 2 * unit := ⟨rfl,rfl,rfl,rfl,rfl⟩

example : TimedHistory.journal opening (project 1 timeline) =
    [⟨none,cover,aOp⟩,⟨some stakeReq,farm,bOp⟩,⟨none,cover,aOp⟩] :=
  (report.2 1).rows

example : Source users opening timeline [aRow] bRow [aRow] 1 stakeReq ∧
    Source users opening timeline [aRow,bRow] aRow [] 0 accepted :=
  ⟨(report.1 [aRow] bRow [aRow] rfl).2 _ _ rfl,
   (report.1 [aRow,bRow] aRow [] rfl).2 _ _ rfl⟩

-- Recover Bob's particular payment from his net loss in the mixed journal.
example : ∃ l r, journal opening timeline = l ++ bRow :: r ∧
    Source users opening timeline l bRow r 1 stakeReq := by
  obtain ⟨l,row,r,req,eq,tag,_,_,_,origin⟩ :=
    (report.2 1).loss 7 1 (by change 0 + 0 < unit; decide)
  have mem : row ∈ [aRow,bRow,aRow] :=
    (show row ∈ journal opening timeline from by rw [eq]; simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl <;> cases tag
  exact ⟨l,r,eq,origin⟩

-- The origin attached to Bob's row gives the exact first availability
-- of his signature at every cutoff, including after Alice's later leak.
example (j : Nat) : SignerTimeline.Before (events timeline) j
    (.signature 1 (CanonicalRequest.signed (population.sha 1) stakeReq.val)) ↔ 1 < j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,origin⟩ :=
    (report.1 [aRow] bRow [aRow] rfl).2 1 stakeReq rfl
  obtain ⟨_,prior,_,_,_,_,_,_,_,_,when⟩ := origin
  rw [observations] at when
  have two := (when 2).mp ((SignerTimeline.request _ 1 stakeReq).mpr
    (.inl (List.mem_cons_of_mem _ List.mem_cons_self)))
  have one : ¬ prior.length < 1 := by
    intro early
    have missing := (SignerTimeline.request _ 1 stakeReq).mp ((when 1).mpr early)
    simp [events,timeline,delivery] at missing
  rw [show prior.length = 1 by omega] at when
  exact when j

-- A refused call adds no charge. The two committed Alice calls reuse
-- the original signing message on opposite sides of Bob's payment.
example : released 0 (project 0 timeline) = [accepted.val] ∧
    Reuse (population.sha 0) (charges 7 0 opening (project 0 timeline)) :=
  ⟨rfl,[],⟨accepted,unit⟩,[],⟨accepted,unit⟩,[],rfl,rfl⟩

-- Bob spends exactly one unit. There is no browser release for his key.
example : ∃ prior, Charged 1 7 1 opening timeline prior ⟨stakeReq,unit⟩ ∧
    Alternative (signer users 1) (project 1 prior) stakeReq := by
  have why := (report.2 1).budget 7 1 (fun _ => unit) [] (List.Subset.refl _)
    (by change 0 + 0 + 0 < unit; decide)
  have only : charges 7 1 opening (project 1 timeline) = [⟨stakeReq,unit⟩] := rfl
  rcases why with ⟨_,_,_,_,_,eq,_⟩ | ⟨c,hit,l,posted,reason⟩
  · rw [only] at eq
    have impossible := congrArg List.length eq
    simp at impossible
    omega
  · rw [only] at hit
    obtain rfl := List.mem_singleton.mp hit
    exact ⟨l,posted,reason.resolve_left (Nat.lt_irrefl _)⟩

-- Alice's exposed key and Bob's exposed password do not justify Bob's
-- tag. Bob's own key exposure only occurs after the call in this control.
def leaked : List Input := [.observe (.exposeKey 0),.observe (.exposePassword 1)]
example : ¬ Timed users (leaked ++ [.invoke bob,.observe (.exposeKey 1)]) := by
  intro ok
  have needed := key_source (l := leaked) (x := bob) (r := [.observe (.exposeKey 1)])
    (k := 1) (req := stakeReq) ok rfl rfl
  simp [leaked,events] at needed

end MixedExample
"""


class MultiSigner(unittest.TestCase):
    def test_one_mixed_history(self):
        build_lean_modules("SoraSwap.BodyCodec", "SoraSwap.MultiSigner", "SoraSwap.BrowserFunding")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=FORMAL, text=True, input=PROGRAM, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
