# SPDX-License-Identifier: Apache-2.0
"""Run public calls from initialization with no hand-supplied farm history."""
from pathlib import Path
import subprocess
import unittest

from lean_test_support import build_lean_modules

FORMAL = Path(__file__).resolve().parents[1] / "formal"

PROGRAM = r"""
import SoraSwap.BodyCodec
import SoraSwap.FarmBudget
import SoraSwap.SignedExample

namespace PublicFarmExample
open SoraSwap FarmCalls
open AssetAccess (Entry approved origins)

def entry : FarmJournal.Labels := fun m => ⟨m.name,true,.assetOps,.write .transfer⟩
def entries := [entry .claim,entry .fund,entry .stake,entry .unstake]
theorem exact_transfer : origins entries .transfer =
    ["farms.farm.claim","farms.farm.fund_rewards","farms.farm.stake","farms.farm.unstake"] := rfl
theorem bundle : Checked entries :=
  FarmCalls.checked (by decide +kernel) (by rw [exact_transfer]; decide +kernel)

def v : FarmCustody.Venue 3 := ⟨2,7,11,1,by decide,2⟩
def opening : Ledger.State 3 :=
  ⟨fun _ => .closed,fun a => if a == 7 then 20 else if a == 11 then 10 else 0,
   fun a x => if a == 7 then [12,8,0][x.val]?.getD 0
     else if a == 11 && x == 1 then 10 else 0⟩
def allow : Ledger.Admit 3 := fun _ _ => true
def deny : Ledger.Admit 3 := fun _ _ => false
def start := initial opening 10
def stake : Request 3 := ⟨10,0,allow,.stake "alpha" 4⟩
def fund : Request 3 := ⟨12,1,allow,.fundRewards 10⟩
def join : Request 3 := ⟨14,1,allow,.stake "beta" 4⟩
def syncNow : Request 3 := ⟨16,1,allow,.syncSlot⟩
def before := [stake,fund,join,syncNow]
def active := run v start before
def denied : Request 3 := ⟨17,0,deny,.claim "alpha"⟩
def exitAll : Request 3 := ⟨17,0,allow,.unstake "alpha" 4⟩
def claimA : Request 3 := ⟨17,0,allow,.claim "alpha"⟩
def claimB : Request 3 := ⟨17,1,allow,.claim "beta"⟩
def later : List (Request 3) :=
  [denied,exitAll,⟨17,1,allow,.stake "alpha" 1⟩,claimA,claimA,claimB,
   ⟨17,1,allow,.stake "beta" 2⟩]
def finish := run v start (before ++ later)

-- No retroactive reward at funding. The first four units belong to
-- alpha alone. The next four are shared equally before the final slot.
example : (run v start [stake,fund]).farm.budget = 10 ∧
    (run v start [stake,fund,join]).farm.budget = 6 ∧ active.farm.budget = 2 ∧
    active.farm.slot = 16 ∧ active.farm.index.value = 1500000000 := ⟨rfl,rfl,rfl,rfl,rfl⟩

example : attempt v active denied = none ∧ commit v active denied = active ∧
    attempt v active ⟨17,1,deny,.stake "fresh" 1⟩ = none ∧
    attempt v active ⟨17,0,allow,.unstake "alpha" 5⟩ = none ∧
    attempt v active ⟨17,1,allow,.claim "missing"⟩ = none ∧
    attempt v active ⟨15,0,allow,.syncSlot⟩ = none ∧
    attempt v finish claimA = none := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Registration survives withdrawal, claims, new names and arbitrary retries.
example (tail : List (Request 3)) (auth : Ledger.Admit 3) (height q : Nat) :
    let s := run v start ((before ++ later) ++ tail)
    attempt v s ⟨height,1,auth,.stake "alpha" q⟩ = none ∧
    attempt v s ⟨height,1,auth,.unstake "alpha" q⟩ = none ∧
    attempt v s ⟨height,1,auth,.claim "alpha"⟩ = none := by
  have old : address finish.positions "alpha" = some (0,0) := rfl
  have kept := permanent v opening 10 (before ++ later) tail _ _ old
  exact nonOwner kept (by decide) v height q auth

def payments : List (FarmJournal.Payment 3) :=
  [⟨.stake,0,4,allow⟩,⟨.fund,1,10,allow⟩,⟨.stake,1,4,allow⟩,
   ⟨.unstake,0,4,allow⟩,⟨.claim,0,7,allow⟩,⟨.claim,1,3,allow⟩,⟨.stake,1,2,allow⟩]
theorem actual : finish.payments = payments := rfl
example : ∃ labels, FarmJournal.Bound entries labels ∧
    Result entries labels v opening finish ∧
    FarmJournal.Result entries labels v opening finish.ledger finish.totals payments := by
  obtain ⟨labels,binding,all⟩ := bundle
  have final : Result entries labels v opening finish := all v opening 10 (before ++ later)
  exact ⟨labels,binding,final,actual ▸ final.journal⟩

example : finish.farm.budget = 0 ∧ finish.totals.stake = 6 ∧
    finish.ledger.balance 7 0 = 12 ∧ finish.ledger.balance 7 1 = 2 ∧
    finish.ledger.balance 7 2 = 6 ∧ finish.ledger.balance 11 0 = 7 ∧
    finish.ledger.balance 11 1 = 3 ∧ finish.ledger.balance 11 2 = 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

open SignedHistory (Call)
open TimedHistory (Step calls events)

def bare (labels : FarmJournal.Labels) (y : FarmJournal.Payment 3) : Call 3 :=
  ⟨FarmJournal.call labels v y,none⟩

def steps {p : SignerTimeline.Population} (labels : FarmJournal.Labels) : List (Step p 3) :=
  (payments.map (bare labels)).map Step.invoke

-- All seven transfers are present. Omitting their tags conceals neither
-- the six-unit stake loss nor the need for payment evidence.
example (p : SignerTimeline.Population) (who : TimedHistory.Signer)
    (decode : FarmBudget.Decode) :
    ∃ labels, FarmJournal.Bound entries labels ∧
      FarmBudget.Mismatch labels v 1 decode finish.payments
        (calls (steps (p := p) labels)) ∧
      ∃ x ∈ calls (steps (p := p) labels), ∃ y ∈ finish.payments,
        x.inv = FarmJournal.call labels v y ∧ x.tag = none ∧
        y.caller = 1 ∧ 0 < y.amount ∧ y.method = .stake := by
  obtain ⟨labels,binding,all⟩ := FarmBudget.checked (entries := entries)
    (by decide +kernel) (by rw [exact_transfer]; decide +kernel)
  let xs := steps (p := p) labels
  have tags : TimedHistory.Timed who xs := by
    intro l x r split req tag
    have mem : Step.invoke x ∈ xs := by rw [split]; simp
    obtain ⟨y,seen,eq⟩ := List.mem_map.mp mem
    cases eq
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp seen
    cases tag
  have same : (calls xs).map Call.inv = finish.payments.map (FarmJournal.call labels v) := rfl
  have result : FarmBudget.Bound entries labels v opening finish :=
    all v opening 10 (before ++ later)
  have loss : finish.ledger.balance 7 1 + ([].map (FarmBudget.limit v 7 decode)).sum <
      opening.balance 7 1 := by change 2 + 0 < 8; decide
  have none : SignedBudget.released who.key xs ⊆ [] := List.Subset.refl _
  have why := (result who xs same tags).2.2 1 (by decide) 7 decode [] none loss
  have empty : SignedBudget.charges 7 1 opening xs = [] := rfl
  refine ⟨labels,binding,?_,?_⟩
  case refine_2 =>
    have short : (TimedHistory.ledger opening xs).balance 7 1 < opening.balance 7 1 := by
      rw [(result who xs same tags).1]
      change 2 < 8
      decide
    have quiet : events xs = [] := rfl
    obtain ⟨x,mem,y,member,inv,noneTag,own,pos,h⟩ :=
      FarmBudget.quiet (by decide +kernel) binding (by decide) same tags
        (by simp [quiet]) (by simp [quiet]) short
    exact ⟨x,mem,y,member,inv,noneTag,own,pos,(h.resolve_right (fun h => by cases h.2)).1⟩
  rcases why with mismatch | ⟨_,_,_,_,_,eq,_⟩ | ⟨_,mem,_⟩
  · exact mismatch
  · rw [empty] at eq
    simp at eq
  · rw [empty] at mem
    cases mem

-- A single deposit has to match both the method and decoded amount.
example (req : CanonicalRequest.Accepted) :
    let y : FarmJournal.Payment 3 := ⟨.stake,0,4,allow⟩
    let x : Call 3 := ⟨FarmJournal.call entry v y,some req⟩
    FarmBudget.Matches (fun _ => some (.stake,4)) y x ∧
    ¬ FarmBudget.Matches (fun _ => some (.fund,4)) y x ∧
    ¬ FarmBudget.Matches (fun _ => some (.stake,3)) y x := by
  simp [FarmBudget.Matches]

-- A tagged transfer justified by an earlier synthetic exposure.
-- The amount decoder interprets this payload as four ledger units.
namespace Tagged
open TimedHistory (Timed)
open SignedBudget (charges Alternative)

def arguments := "{\"amount\":\"0.0000000000000000000000000004\",\"position\":\"alpha\"}"
def original : Submission.Fields
  | "authority" => some "alice"
  | "contract_address" => some "fixture-farm"
  | "entrypoint" => some "stake"
  | "payload" => some arguments
  | _ => none
def fields := Submission.assemble
  ⟨original,SignatureEncoding.encode arguments.toUTF8.data.toList,"{}","fixture-pub",SignedExample.sig⟩
theorem valid_fields : BodyCodec.Valid fields := by
  apply BodyCodec.valid_submission
  · change BodyCodec.Valid original
    intro k s val
    unfold original at val
    split at val <;> cases val <;> decide
  · change BodyCodec.framed "{}"
    decide

def body := BodyCodec.encode fields
def request : CanonicalRequest.Accepted :=
  ⟨⟨SignedExample.network.bytes,Submission.post,Submission.callPath,[],body,10,[65]⟩,
    SignedExample.network.size,by decide,by decide⟩
def users : SignerTimeline.Population :=
  ⟨SignedExample.blake,fun _ => SignedExample.sk,fun _ => SignedExample.pk,
    fun _ => SignedExample.sha,fun _ => BodyCodec.encode,fun _ => BodyCodec.decode⟩
def alice : TimedHistory.Signer :=
  ⟨0,"alice",fun a => if a = "fixture-farm" then some "farms.farm" else none⟩
def payment : FarmJournal.Payment 3 := ⟨.stake,0,4,allow⟩
def tagged (labels : FarmJournal.Labels) : Call 3 :=
  ⟨FarmJournal.call labels v payment,some request⟩
def leak : Step users 3 := .observe (.exposeKey 0)
def timeline (labels : FarmJournal.Labels) := [leak,.invoke (tagged labels)]
def decode (q : Nat) : FarmBudget.Decode := fun req =>
  let f := users.fields 0 req.body
  if f "entrypoint" = some "stake" ∧ f "payload" = some arguments then some (.stake,q) else none

theorem read : users.fields 0 request.val.body = fields := by
  simp only [users, request, body]
  exact BodyCodec.round_trip valid_fields

theorem amount (q : Nat) : decode q request.val = some (.stake,q) := by
  unfold decode
  rw [read]
  rfl

theorem timed {labels : FarmJournal.Labels} (binding : FarmJournal.Bound entries labels) :
    Timed alice (timeline labels) := by
  intro l x r split req tag
  simp [timeline,leak,List.cons_eq_append_iff] at split
  obtain ⟨_,rfl,rfl,rfl,rfl⟩ := split
  obtain rfl := Option.some.inj (show some request = some req from tag)
  refine ⟨rfl,(SignerTimeline.request [.exposeKey 0] 0 request).mpr (.inl List.mem_cons_self),
    SignedExample.sig,"fixture-farm","farms.farm","stake",?_,?_,?_,?_,rfl,(binding .stake).2.1⟩
  all_goals
    change users.fields 0 request.val.body _ = _
    rw [read]
    rfl

example : ¬ Timed alice [.invoke (tagged entry),leak] := by
  intro ok
  have seen := (ok [] _ _ rfl request rfl).2.1
  have used := (SignerTimeline.request ([] : List (SignerTimeline.Event users)) 0 request).mp seen
  simp at used

-- With an exact decoder the only possible explanation for this debit is
-- the exposure. Changing the decoded amount from four to three is a mismatch.
example : ∃ labels, FarmJournal.Bound entries labels ∧
    FarmBudget.Covered 7 v 0 (decode 4) (calls (timeline labels)) ∧
    FarmBudget.Mismatch labels v 0 (decode 3) [payment] (calls (timeline labels)) ∧
    Alternative alice [leak] request := by
  obtain ⟨labels,binding,all⟩ := FarmBudget.checked (entries := entries)
    (by decide +kernel) (by rw [exact_transfer]; decide +kernel)
  let xs := timeline labels
  have same : (calls xs).map Call.inv = [payment].map (FarmJournal.call labels v) := rfl
  have clean : ¬ FarmBudget.Mismatch labels v 0 (decode 4) [payment] (calls xs) := by
    rintro ⟨x,hx,y,hy,_,_,_,bad⟩
    obtain rfl := List.mem_singleton.mp (show x ∈ [tagged labels] from hx)
    obtain rfl := List.mem_singleton.mp hy
    exact bad ⟨request,rfl,amount 4⟩
  refine ⟨labels,binding,FarmBudget.covered (by decide) same clean,?_,?_⟩
  · refine ⟨tagged labels,List.mem_cons_self,payment,List.mem_cons_self,rfl,rfl,.inl rfl,?_⟩
    rintro ⟨req,tag,wrong⟩
    obtain rfl := Option.some.inj (show some request = some req from tag)
    rw [amount] at wrong
    contradiction
  have result := all v opening 10 [stake] alice xs same (timed binding)
  have why := result.2.2 0 (by decide) 7 (decode 4) [] (List.Subset.refl _)
    (by change 8 + 0 < 12; decide)
  have only : charges 7 0 opening xs = [⟨request,4⟩] := rfl
  rcases why with bad | ⟨_,_,_,_,_,eq,_⟩ | ⟨c,mem,prior,x,posted,cause⟩
  · exact False.elim (clean bad)
  · rw [only] at eq
    have impossible := congrArg List.length eq
    simp at impossible
    omega
  · rw [only] at mem
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨_,_,split,_⟩ := posted
    simp [xs,timeline,leak,List.cons_eq_append_iff] at split
    obtain ⟨_,rfl,rfl,rfl,rfl⟩ := split
    exact cause
end Tagged

end PublicFarmExample
"""


class FarmCalls(unittest.TestCase):
    def test_full_methods(self):
        build_lean_modules("SoraSwap.BodyCodec", "SoraSwap.FarmBudget", "SoraSwap.SignedExample")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=FORMAL, text=True, input=PROGRAM, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
