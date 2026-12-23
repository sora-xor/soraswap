# SPDX-License-Identifier: Apache-2.0
"""Local bridge history with shared reserves and changing admission rules."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeBridgeHistory
open SoraSwap CodeBridgeHistory
open Settlement (Controls Registry Call State initial settle)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

-- Routes 0 and 1 share a key, and route 2 shares the same custody balance.
-- Route 3 is a foreign representation of the same coin. Route 4 has a
-- different vault, but sends its entire release into the first vault.
def catalog : Registry 4 :=
  ⟨fun r => if r ≤ 1 then 4 else r+3,fun _ => 10,
    fun k => if k = 7 then 2 else 1,fun k => if k = 6 then 77 else 0⟩
def till : Ledger.State 4 :=
  ⟨fun _ => .unlimited,fun c => if c = 10 then 118 else 0,
   fun c i => if c ≠ 10 then 0 else if i = 0 then 100 else if i = 1 then 11 else if i = 2 then 7 else 0⟩
def start := initial till
theorem backed : Ledger.Backed start.ledger := by
  intro c
  by_cases hit : c = 10 <;> simp [start,initial,till,hit] <;> decide +kernel
def on (proof : Fin 4) : Controls 4 := ⟨fun r => r ≤ 4,fun _ => true,fun _ => false,proof⟩
def grant : Ledger.Admit 4 := fun _ _ => true
def deny : Ledger.Admit 4 := fun _ _ => false
def send (route id q : Nat) : Call 4 := ⟨route,id,q,.send 0 (id+20)⟩
def recv (route id q : Nat) (actor dst : Fin 4) : Call 4 := ⟨route,id,q,.receive actor dst⟩
def ok (e : Call 4) : Attempt 4 := ⟨on 3,grant,e⟩
def early := [send 0 100 12, send 1 101 8, send 2 102 5, send 3 103 7, send 4 104 6, send 0 105 2]
def late := [recv 1 100 9 3 2, recv 2 201 3 3 1, recv 3 202 5 2 1, recv 4 203 6 3 1]
def refused : List (Attempt 4) :=
  [⟨{on 3 with paused := fun _ => true},grant,send 0 100 6⟩,
   ⟨{on 3 with enabled := fun _ => false},grant,send 0 100 6⟩,
   ⟨on 3,deny,send 0 100 6⟩,ok (send 5 100 6),ok (send 0 100 0),
   ok (send 0 100 101),ok ⟨0,100,1,.send 1 500⟩]
def attempts : List (Attempt 4) :=
  refused ++ early.map ok ++
  [ok (send 3 100 1), -- replay via another route
   ok (recv 2 100 6 3 2), -- exceeds this key's lock despite shared surplus
   ⟨on 3,deny,recv 1 100 9 3 2⟩,ok (recv 1 100 9 3 2),
   ⟨on 2,grant,recv 3 100 2 2 0⟩, -- consumed across routes and authorities
   ⟨on 3,deny,recv 2 201 3 3 1⟩, -- retirement needs no ledger packet
   ⟨on 2,grant,recv 3 202 5 3 1⟩, -- former proof authority
   ⟨on 2,grant,recv 3 202 5 2 1⟩,
   ok (recv 4 203 6 3 1)]
def finish := (run catalog start attempts).1
def calls := (run catalog start attempts).2
"""


class BridgeHistoryTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeBridgeHistory")

    def test_rollback_and_accepted_positions(self):
        check_bundle(MODEL + """
example : run catalog start refused = (start,[]) := rfl
example : calls = early ++ late := rfl
example : (packets catalog calls).length = 9 := by decide +kernel
example : Ledger.run grant till (packets catalog calls) = some finish.ledger :=
  replay (accepted catalog start attempts)
example : (calls.map fun e => (e.outgoing,e.id)).Nodup := unique catalog start attempts
example : (run catalog start (refused ++ attempts)) = (finish,calls) := by
  rw [cut]
  rfl
""", ROOT / "formal")

    def test_nonce_sequence_and_permanent_outbound_terms(self):
        check_bundle(MODEL + """
example : sent 0 calls = [100,105] ∧ sent 1 calls = [101] := by decide +kernel
example : ((sent 0 calls).map fun i => (finish.outbound i).map (·.nonce)) =
    [some 1,some 2] := numbered (accepted catalog start attempts) 0
example : finish.nextNonce 0 = 3 ∧ finish.nextNonce 1 = 2 ∧ finish.nextNonce 6 = 1 :=
  by decide +kernel
example : finish.outbound 105 = some ⟨0,0,125,2,2⟩ := rfl
example (controls : Controls 4) (auth : Ledger.Admit 4) (actor : Fin 4) (r q dst : Nat) :
    settle catalog controls auth finish ⟨r,105,q,.send actor dst⟩ = none := by
  have hit : send 0 105 2 ∈ (run catalog start attempts).2 := by
    change send 0 105 2 ∈ early ++ late
    apply List.mem_append_left
    simp [early]
  exact noReplay (f := ⟨r,105,q,.send actor dst⟩) hit rfl rfl controls auth
""", ROOT / "formal")

    def test_authority_rotation_and_message_finality(self):
        check_bundle(MODEL + """
example : finish.consumed 100 ∧ finish.consumed 201 ∧ finish.consumed 202 ∧
    finish.consumed 203 ∧ finish.consumed 105 = false := by decide +kernel
example (controls : Controls 4) (auth : Ledger.Admit 4) (actor dst : Fin 4) (r q : Nat) :
    settle catalog controls auth finish ⟨r,201,q,.receive actor dst⟩ = none := by
  have hit : recv 2 201 3 3 1 ∈ (run catalog start attempts).2 := by
    change recv 2 201 3 3 1 ∈ early ++ late
    apply List.mem_append_right
    simp [late]
  exact noReplay (f := ⟨r,201,q,.receive actor dst⟩) hit rfl rfl controls auth
example : ∃ a ∈ attempts, a.call = recv 3 202 5 2 1 ∧ a.controls.proofAuthority = 2 := by
  have split : (run catalog start attempts).2 =
      (early ++ [recv 1 100 9 3 2,recv 2 201 3 3 1]) ++
        recv 3 202 5 2 1 :: [recv 4 203 6 3 1] := rfl
  obtain ⟨a,mem,call,_,_,_,_,who⟩ := saved split
  exact ⟨a,mem,call,who.1.symm⟩
""", ROOT / "formal")

    def test_shared_custody_mints_burns_and_retirements(self):
        check_bundle(MODEL + """
open BridgeCustody (Group Protected allocated)
def keys := [4,5]
example : finish.ledger.supply 10 = 116 ∧ finish.ledger.balance 10 0 = 60 ∧
    finish.ledger.balance 10 1 = 40 ∧ finish.ledger.balance 10 2 = 16 ∧
    finish.locked 4 = 13 ∧ finish.locked 5 = 2 ∧ finish.locked 7 = 0 ∧
    (calls.map (extra catalog 10 1)).sum = 14 := by decide +kernel
example : Ledger.Backed finish.ledger := (summary catalog start attempts backed 4 10 1).1
example : allocated keys finish + 11 + 14 = finish.ledger.balance 10 1 := by
  have group : Group catalog 10 1 keys := by
    constructor
    · decide +kernel
    · intro k h
      simp [keys] at h
      rcases h with rfl|rfl <;> decide +kernel
  have safe : ∀ e ∈ calls, Protected catalog 10 1 keys e := by
    change ∀ e ∈ early ++ late, Protected catalog 10 1 keys e
    simp [early,late,send,recv,Protected,catalog,keys]
  exact vault (accepted catalog start attempts) group safe
example : (early.map (Settlement.localFlow catalog 4 false)).sum + 9 ≤
    start.locked 4 + (early.map (Settlement.localFlow catalog 4 true)).sum := by
  have split : (run catalog start attempts).2 =
      early ++ recv 1 100 9 3 2 :: [recv 2 201 3 3 1,recv 3 202 5 2 1,recv 4 203 6 3 1] := rfl
  exact funded split rfl rfl backed
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
