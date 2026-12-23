# SPDX-License-Identifier: Apache-2.0
"""Offline Lean checks for an interleaved, synthetic multiuser timeline."""
from pathlib import Path
import subprocess
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]

FIXTURE = """
import SoraSwap.SignerTimeline
import SoraSwap.BrowserExample

namespace TimelineFixture
open SoraSwap SoraSwap.SignerTimeline
open BrowserExample (delivery)
open SignedExample (blake sha sig)

def seed (b : UInt8) : SigningBoundary.Seed := ⟨List.replicate 32 b,by simp⟩
def users : Population :=
  ⟨blake,fun k => if k = 0 then SignedExample.sk else seed 1,
    fun k => if k = 0 then SignedExample.pk else seed 2,fun _ => sha,
    fun _ => BodyCodec.encode,fun _ => BodyCodec.decode⟩
abbrev Step := Event users

def bob : SignedCalls.Other (users.context 1) where
  req := ⟨⟨SignedExample.network.bytes,[71],[47],[],[],3,[65]⟩,
    SignedExample.network.size, by decide, by decide⟩
  scope := ⟨.browser none,true,true,true,"bob","network","test","test"⟩
  outbound := "bob"
  reached := rfl
  excluded := fun eq => by contradiction

def submit : Step := .send 0 (.browser delivery)
def early : List Step := [.send 1 (.other (.other bob)), .exposePassword 0,
  .detached 0 delivery.exchange, .exposeKey 1]
def timeline : List Step := early ++ [submit, .send 0 (.other (.call delivery.sent)), .exposeKey 0]
def accepted : CanonicalRequest.Accepted := ⟨delivery.sent.req,delivery.sent.valid⟩
def http := CanonicalRequest.signed sha accepted.val
def tx := SignedExample.transaction

theorem absent : ¬ Before timeline 4 (.signature 0 http) := by
  change ¬ SignerIsolation.Known (world early) (.signature 0 (CanonicalRequest.signed (users.sha 0) accepted.val))
  rw [request]
  simp [early]

theorem present : Before timeline 5 (.signature 0 http) :=
  (request (timeline.take 5) 0 accepted).mpr
    (.inr ⟨.browser delivery,by simp [timeline,early,submit],rfl⟩)

-- Transaction signing occurs separately, before the HTTP request.
theorem inner : Before timeline 3 (.signature 0 tx) :=
  signature.mpr ⟨.detached 0 delivery.exchange,by simp [timeline,early],
    .inr (.inl ⟨_,rfl,rfl⟩)⟩

example : delivery.exchange.feeValid ∧ delivery.exchange.keyBound ∧
    ∀ j, Before timeline j (.signature 0 tx) ↔ 2 < j := by
  have no : ¬ Before timeline 2 (.signature 0 tx) := by
    rw [Before,signature]
    simp [timeline,early,Offers]
  obtain ⟨l,e,right,split,hi,threshold,why⟩ :=
    transaction (p := users) SignedExample.payload SignedExample.transaction_size inner
  have lo : ¬ l.length < 2 := fun lt => no ((threshold 2).mpr lt)
  have index : l.length = 2 := by omega
  have position : timeline[2]? = some e := by
    rw [split,List.getElem?_append_right (by omega),index]
    rfl
  have actual : Event.detached (p := users) 0 delivery.exchange = e := Option.some.inj position
  subst e
  rcases why with leak | ⟨x,whereAt,_,_,_,_,_,_,key,fee,_⟩
  · contradiction
  rcases whereAt with one | ⟨_,eq,_⟩
  · cases one
    exact ⟨fee,key,by rw [← index]; exact threshold⟩
  · contradiction

example : Before timeline 4 (.pair (.key 1) (.pair (.password 0) (.signature 0 tx))) ∧
    ¬ Before timeline 4 (.key 0) ∧ ¬ Before timeline 4 (.password 1) := by
  have sides := credentials timeline 4 1 0
  have target := credentials timeline 4 0 1
  exact ⟨.pair (sides.1.mpr (by simp [timeline,early]))
    (.pair (sides.2.mpr (by simp [timeline,early])) (monotone (by decide) _ inner)),
    by rw [target.1]; simp [timeline,early],by rw [target.2]; simp [timeline,early]⟩

example (futureEvents : List Step) :
    ¬ Before (early ++ futureEvents) 4 (.signature 0 http) := by
  rw [future early futureEvents [submit,.send 0 (.other (.call delivery.sent)),.exposeKey 0]
    (by decide) _]
  exact absent

-- Derive the release from knowledge at the *last* cut, where the target
-- key has already leaked and a later non-browser classification is present.
example : BrowserSubmission.Bound delivery sig ∧
    ∀ j, Before timeline j (.signature 0 http) ↔ 4 < j := by
  have final := monotone (j := 7) (by decide) _ present
  obtain ⟨l,e,right,split,_,cause,threshold⟩ :=
    origin (k := 0) accepted sig rfl BrowserExample.bound.evidence.signature final
  have lo : ¬ l.length < 4 := fun lt => absent ((threshold 4).mpr lt)
  have hi : l.length < 5 := (threshold 5).mp present
  have index : l.length = 4 := by omega
  have position : timeline[4]? = some e := by
    rw [split,List.getElem?_append_right (by omega),index]
    rfl
  have actual : submit = e := Option.some.inj position
  subst e
  refine ⟨?_,by rw [← index]; exact threshold⟩
  rcases cause with leak | ⟨s,eq,_,different,_⟩ | ⟨s,eq,_⟩ | ⟨d,eq,_,bound⟩
  · contradiction
  · cases eq; exact False.elim (different rfl)
  · cases eq
  · cases eq; exact bound

-- The later disclosure really does change arbitrary signing capability.
example : ¬ (∀ m, Before timeline 6 (.signature 0 m)) ∧
    (∀ m, Before timeline 7 (.signature 0 m)) := by
  rw [arbitrary,arbitrary]
  simp [timeline,early,submit]
end TimelineFixture
"""


class SignerTimeline(unittest.TestCase):
    def test_interleaved_disclosures(self):
        build_lean_modules("SoraSwap.SignerTimeline", "SoraSwap.BrowserExample")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", text=True, input=FIXTURE, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
