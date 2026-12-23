# SPDX-License-Identifier: Apache-2.0
"""Check the four principal ABI layouts and cross-record disclosure."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle


class PrincipalDisclosure(unittest.TestCase):
    def test_fields_and_boundaries(self):
        build_lean_modules("SoraSwap.CodeC10PrincipalIsolation", "SoraSwap.CodeC10FrameChecks",
                           "SoraSwap.CodeC10PrincipalChecks")
        check_bundle("""
import SoraSwap.CodeC10PrincipalIsolation
import SoraSwap.CodeC10FrameChecks
import SoraSwap.CodeC10PrincipalChecks

open SoraSwap
open CodeC10FrameChecks (ctx start frame entry)
open CodeC10PrincipalChecks (fixture user coin amount)
open CodeC10PrincipalPackets (values read)
open CodeC10PrincipalDisclosure (screen)
open CodeC10HostFrame (Word Request)
open CodeC10GuestCalls (Invocation)
open CodeC10PrincipalTree (Visit)
open IdentifierFrame (envelope)

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 512

-- Isolate the wire reader using the certified entry's initial memory.
-- Service reachability is a separate premise of the combined proof.
def guest : Invocation :=
  ⟨⟨"fixture.test",true,.anyone,.write .transfer⟩,ctx true,entry,start,fixture.space.mem,1⟩
def cut (id : Nat) (a b c d e : Word) : Visit :=
  let st := CodeC10Guest.initial (ctx true) entry start fixture.space.mem frame
  ⟨guest,⟨0,id,st.trail,fun i => match i with
    | 10 => a | 11 => b | 12 => c | 13 => d | 14 => e | _ => 0,0⟩⟩

def register := cut 0x20 0x200000 0x200300 29 1 0x200400
def mint := cut 0x22 0x200100 0x200000 0x110000 0 0
def burn := cut 0x23 0x200200 0x200000 0x110000 0 0
def send := cut 0x2c 0x200100 0x200200 0x200000 0x110000 0

example : [register,mint,send,burn].mapM read = some
    [[envelope coin,CodeC10PrincipalValue.sale,envelope (.domain "soraswap" "universal")],
     [envelope (user 17),envelope coin,amount],
     [envelope (user 17),envelope (user 18),envelope coin,amount],
     [envelope (user 18),envelope coin,amount]] := by rfl

-- Invalid domain or amount pointers cannot be skipped. An unexpected
-- scope also causes a fifth pointer read, before the ABI rejects it.
example : read (cut 0x20 0x200000 0x200300 29 1 0x101000) = none ∧
    read (cut 0x23 0x200200 0x200000 0x110001 0 0) = none ∧
    read (cut 0x2c 0x200100 0x200200 0x200000 0x110000 0x101000) = none ∧
    values (n := 2) ⟨⟨7,.registerOnce⟩,none,none⟩ = none := by decide +kernel

-- Replace a byte in unused stack memory. The fixture establishes the
-- same initial-data relation used by the whole-tree isolation proof.
def stale : CodeC10Region.Memory := fun i =>
  if i = 0x30fff8 then 0x5a else guest.mem i

theorem sameGuest : CodeC10GuestIsolation.Same guest {guest with mem := stale} := by
  apply CodeC10GuestIsolation.Same.replace
  intro d init
  have prepared : CodeC10Guest.setup guest.ctx guest.root guest.regs = some frame :=
    CodeC10FrameChecks.setup true
  rw [prepared] at init
  cases init
  constructor
  · intro i low _
    unfold CodeC10FrameAccess.floor at low
    exact (ite_eq_right (by omega : i ≠ 0x30fff8)).symm
  · intro i arg
    have bound : i < 0x100008 := by
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp arg).2
    exact (ite_eq_right (by omega : i ≠ 0x30fff8)).symm

example (m : CodeC10PrincipalBatch.Policy) (s : CodeC10Guest.State)
    (r : Request 2) (ran : CodeC10DeliveryPacket.state mint.guest mint.event.cut = some s)
    (typed : CodeC10PrincipalFrame.fields CodeC10PrincipalChecks.ctx
      (CodeC10PrincipalBatch.frame mint m s) mint.window r) :
    read mint = read {mint with guest := {guest with mem := stale}} :=
  CodeC10PrincipalIsolation.packet ⟨sameGuest,rfl⟩ ran typed

-- Both inputs resolve to 0. The source capture names account 17, so
-- the different spelling for account 18 must be refused.
def shared : CodeC10PrincipalValue.Context 2 :=
  {CodeC10PrincipalChecks.ctx with account := fun _ => some 0}
def names : CodePublicFrame.Names 2 :=
  ⟨fun _ => Identifier.text 369 coin,fun _ => Identifier.text 369 (user 17)⟩

example : CodeC10PrincipalNames.agrees shared names (envelope (user 17)) = true ∧
    CodeC10PrincipalNames.agrees shared names (envelope (user 18)) = false := by
  have p : IdentifierFrame.parse shared.profile (envelope (user 17)) = some (user 17) := by rfl
  have q : IdentifierFrame.parse shared.profile (envelope (user 18)) = some (user 18) := by rfl
  have distinct : Identifier.text 369 (user 17) ≠ Identifier.text 369 (user 18) := by
    intro same
    have eq := I105.unique (a := [4,1] ++ List.replicate 48 17)
      (b := [4,1] ++ List.replicate 48 18) (d := 369) (e := 369) (by decide) (by decide) same
    exact (by decide : _ ≠ _) eq.2
  simp only [CodeC10PrincipalNames.agrees,p,q]
  change (Identifier.text 369 (user 17) == Identifier.text 369 (user 17)) = true ∧
    (Identifier.text 369 (user 17) == Identifier.text 369 (user 18)) = false
  simp [distinct]

example (c : CodeC10PrincipalValue.Context 2) (n : CodePublicFrame.Names 2)
    (bs : SigningFiles.Bytes) (i : Ledger.Asset) (ok : Identifier.Valid c.profile (.asset bs))
    (found : c.asset (Identifier.text c.chain (.asset bs)) = some i)
    (wrong : n.asset i ≠ Identifier.text c.chain (.asset bs)) :
    CodeC10PrincipalNames.agrees c n (envelope (.asset bs)) = false := by
  have seen := IdentifierFrame.exact.mpr ⟨ok,rfl⟩
  simp [CodeC10PrincipalNames.agrees,seen,found,wrong]

def codecs : ResponseTokens.Codecs := ⟨id,id,id⟩
def login : ClientEcho.Credentials := ⟨none,some ("user","ABC"),[]⟩
def tag : StateRoot.Word := ⟨List.replicate 32 0,by simp⟩
def users : SignerTimeline.Population :=
  ⟨id,fun _ => tag,fun _ => tag,fun _ => id,fun _ _ => [],fun _ _ _ => none⟩
def log : List (SignerTimeline.Event users) := []

example : screen log codecs login [] ["ABC"] [] [] [[[65],[66]],[[67]]] = none ∧
    screen log codecs login [] [] [(true,[65])] [(true,[67])] [[[66]]] = none ∧
    screen log codecs login [] [] [(true,[65])] [(true,[68])] [[[66]]] = some [65,66,68] ∧
    screen log codecs login [0] [] [] [] [] = none ∧
    screen log codecs login [] [] [(false,[])] [] [] = none ∧
    screen log codecs login [] [] [] [(false,[])] [] = none := by decide +kernel
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
