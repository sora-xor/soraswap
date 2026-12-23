# SPDX-License-Identifier: Apache-2.0
"""Kernel checks for ordered byte selections across C10 asset channels."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle, theorem_audit


class Slices(unittest.TestCase):
    def test_selections(self):
        build_lean_modules("SoraSwap.CodeC10Slices")
        source = r"""
import Lean
import SoraSwap.CodeC10Slices
open SoraSwap CodeC10Privacy CodeC10Slices
open ClientEcho (utf8)
open SigningFiles (Bytes)
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option Elab.async false

def codec : ResponseTokens.Codecs := ⟨id,id,id⟩
def inputs (t : String) : ClientEcho.Credentials := ⟨none,none,[t]⟩

-- Dummy population with constant repeated bytes for each profile.
def people : SignerTimeline.Population :=
  ⟨id,fun i => ⟨List.replicate 32 (UInt8.ofNat i),by simp⟩,
    fun _ => ⟨List.replicate 32 0,by simp⟩,fun _ => id,fun _ _ => [],fun _ _ _ => none⟩
def names : CodePublicFrame.Names 2 :=
  ⟨fun i => if i = 10 then "éc" else "p",fun _ => "holder"⟩
def packets := projected names [⟨10,.registerOnce⟩,⟨11,.registerOnce⟩]
  [["h","i","Z","m"],["a","b","c","n"]]
def usual (ps : List Packet) (t : String) :=
  CodeC10Prefixes.approve codec (inputs t) (p := people) [] [] [t] (fun ch => chunks ch ps)
def permit (ps : List Packet) (t : String) :=
  approve codec (inputs t) (p := people) [] [] [t] ps
def files (xs : List String) := xs.map fun s => (true,utf8 s)

-- The first é occupies two bytes. The middle range covers two frame
-- fields, and the final p comes from the second registration.
def headParts : List Slice := [⟨.publication,2,1⟩,⟨.frame,3,2⟩]
def joined := headParts ++ [⟨.combined,11,1⟩]
def safeOrder := headParts ++ [⟨.combined,10,2⟩]

theorem channels :
    stream .publication packets = utf8 "écmpn" ∧
    stream .frame packets = utf8 "échiZmpabcn" ∧
    stream .combined packets = utf8 "écméchiZmpnpabcn" ∧
    usual packets "chip" = true := by decide +kernel

theorem mixed :
    select packets joined = some (utf8 "chip") ∧
    captured (files ["ch","i","p"]) = utf8 "chip" ∧
    permit packets "chip" joined (files ["ch","i","p"]) = false ∧
    permit packets "chip" joined (files ["chip"]) = false ∧
    permit packets "other" joined (files ["ch","i","p"]) = true := by decide +kernel

-- A complete escape appears only after the selections are joined.
def escaped := [CodeC10Events.expand (.register,some ["\\u0","0","4","!","1"])]
def pieces : List Slice := [⟨.publication,0,3⟩,⟨.frame,3,2⟩,⟨.combined,10,1⟩]

theorem escape :
    usual escaped "A" = true ∧
    select escaped pieces = some (utf8 "\\u0041") ∧
    OutputEscapes.decode (utf8 "\\u0041") = utf8 "A" ∧
    permit escaped "A" pieces (files ["\\","u00","41"]) = false := by decide +kernel

theorem bounds :
    select packets [⟨.publication,0,1⟩,⟨.frame,1,1⟩] = some (utf8 "é") ∧
    permit packets "chip" [⟨.publication,6,0⟩] [] = true ∧
    select packets [⟨.publication,7,0⟩] = none ∧
    permit packets "chip" [⟨.publication,7,0⟩] [] = false ∧
    select packets (headParts ++ [⟨.frame,11,2⟩]) = none ∧
    permit packets "chip" (headParts ++ [⟨.frame,11,2⟩]) (files ["chin"]) = false := by
  decide +kernel

def good := files ["ch","","imp"]
theorem accepted : permit packets "chip" safeOrder good = true := by decide +kernel

theorem exactRead :
    select packets safeOrder = some (utf8 "chimp") ∧
    select packets safeOrder.reverse = some (utf8 "mphic") ∧
    permit packets "chip" safeOrder.reverse good = false ∧
    permit packets "chip" safeOrder (files ["chim"]) = false ∧
    permit packets "chip" safeOrder (files ["chimps"]) = false ∧
    permit packets "chip" safeOrder [(true,utf8 "ch"),(false,utf8 "imp")] = false ∧
    permit packets "chip" safeOrder (good ++ [(false,[])]) = false := by decide +kernel

theorem repartition :
    permit packets "chip" safeOrder (files ["chimp"]) = true ∧
    permit packets "chip" safeOrder (files ["c","hi","m","p"]) = true := by
  constructor
  all_goals
    refine (CodeC10Slices.partition (reads := good) ?_ ?_ ?_).mp accepted
    · decide +kernel
    · simp [good,files]
    · simp [files]

theorem earlierSelection :
    ∃ bs, select packets headParts = some bs ∧ List.IsPrefix bs (utf8 "chimp") ∧
      permit packets "chip" headParts [(true,bs)] = true := by
  have same : captured good = utf8 "chimp" := by decide +kernel
  rw [← same]
  exact earlier accepted ⟨[⟨.combined,10,2⟩],rfl⟩

-- A successful scan still requires the selected idle signer to be covered.
def dummy : ClientEcho.Credentials :=
  ⟨none,none,[SigningKeys.encode .secret true (people.secret 7)]⟩
def single : List Slice := [⟨.publication,2,1⟩]
def idle (i : Nat) (k : ClientEcho.Credentials) :=
  approve codec k (p := people) [] [i] [] packets single (files ["c"])

theorem required :
    idle 7 dummy = true ∧ idle 8 dummy = false ∧ idle 7 (inputs "chip") = false ∧
    approve codec dummy (p := people) [.exposeKey 7] [] [] packets single (files ["c"]) =
      false := by decide +kernel

theorem idleProtection : PrivateCoverage.Protected (people.secret 7) (utf8 "c") := by
  have cut : List.IsPrefix (utf8 "c") (captured (files ["c"])) := ⟨[],rfl⟩
  exact ((protectedPrefix required.1 cut).1 7 (.inr (by simp))).1
"""
        names = ("channels", "mixed", "escape", "bounds", "accepted", "exactRead", "repartition",
                 "earlierSelection", "required", "idleProtection")
        check_bundle(source + theorem_audit(names), ROOT / "formal")
