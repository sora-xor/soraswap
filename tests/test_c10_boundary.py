# SPDX-License-Identifier: Apache-2.0
"""C10 boundary examples with synthetic public fields and dummy text."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle, theorem_audit


class Boundary(unittest.TestCase):
    def test_composition(self):
        build_lean_modules("SoraSwap.CodeC10Prefixes")
        source = r"""
import Lean
import SoraSwap.CodeC10Prefixes
open SoraSwap SoraSwap.CodeC10Privacy SoraSwap.CodeC10Boundary
open ClientEcho (utf8)
open OutputEscapes (decode)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def codec : ResponseTokens.Codecs := ⟨id,id,id⟩
def inputs (t : String) : ClientEcho.Credentials := ⟨none,none,[t]⟩
def test (ch : Channel) (ps : List Packet) (t : String) :=
  ClientEcho.Projection.passed codec (inputs t) (chunks ch ps)

theorem criterion (ch : Channel) (l r : List Packet) (t : String)
    (left : test ch l t = true) (right : test ch r t = true) :
    Join codec (inputs t) (stream ch l) (stream ch r) ↔ test ch (l ++ r) t = true := by
  rw [test,passed_iff,stream_append]
  exact (safe_append ((passed_iff ch l).mp left) ((passed_iff ch r).mp right)).symm

def first := [CodeC10Events.expand (.register,some ["Q","a","b","c","Z"])]
def last := [CodeC10Events.expand (.register,some ["G","e","f","g","Y"])]
def combinedChecks (t : String) :=
  [Channel.publication,.frame,.combined].map fun ch => test ch (first ++ last) t

theorem independent :
    combinedChecks "QZG" = [false,true,true] ∧
    combinedChecks "ZGe" = [true,false,true] ∧
    combinedChecks "cZGY" = [true,true,false] := by decide +kernel

theorem crossings :
    ¬ Join codec (inputs "QZG") (stream .publication first) (stream .publication last) ∧
    ¬ Join codec (inputs "ZGe") (stream .frame first) (stream .frame last) ∧
    ¬ Join codec (inputs "cZGY") (stream .combined first) (stream .combined last) ∧
    Join codec (inputs "quiet") (stream .combined first) (stream .combined last) := by
  rw [criterion .publication first last "QZG" (by decide +kernel) (by decide +kernel),
      criterion .frame first last "ZGe" (by decide +kernel) (by decide +kernel),
      criterion .combined first last "cZGY" (by decide +kernel) (by decide +kernel),
      criterion .combined first last "quiet" (by decide +kernel) (by decide +kernel)]
  decide +kernel

def field (s : String) : List Packet := [(.mint,some ([s],[s]))]

-- Neither separate decode has the forbidden byte. Joining the raw input
-- completes an escape, placing the whole match inside the resumed output.
theorem escape :
    ¬ List.IsInfix (utf8 "A") (decode (utf8 "\\u00") ++ decode (utf8 "41")) ∧
    decode (utf8 "\\u00" ++ utf8 "41") = utf8 "A" ∧
    ¬ Join codec (inputs "A") (stream .frame (field "\\u00")) (stream .frame (field "41")) := by
  rw [criterion .frame (field "\\u00") (field "41") "A" (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem pair :
    (CodeC10Boundary.split (utf8 "x\\uD83D\\uDE0")).2.length = 11 ∧
    decode (utf8 "x\\uD83D\\uDE0" ++ utf8 "0") = utf8 "x😀" ∧
    ¬ Join codec (inputs "😀") (stream .publication (field "x\\uD83D\\uDE0"))
      (stream .publication (field "0")) := by
  rw [criterion .publication (field "x\\uD83D\\uDE0") (field "0") "😀"
      (by decide +kernel) (by decide +kernel)]
  decide +kernel

def pieces (t : String) (xs : List String) :=
  CodeC10Scan.run codec (inputs t) CodeC10Scan.start (xs.map utf8)

theorem boundaries :
    pieces "chip" ["x","c","","hi","p","y"] = false ∧
    pieces "chip" ["c","hi","P"] = true ∧
    pieces "chip" ["c","h","\\u0","0","69","p"] = false ∧
    pieces "😀" ["\\uD","83D\\u","DE0","0"] = false ∧
    pieces "😀" ["\\uD","83D\\u","DE0","1"] = true ∧
    pieces "A" ["\\u00","41"] = false ∧
    pieces "A" ["\\u00"] = true ∧
    pieces "A" [] = true := by
  decide +kernel

theorem interrupted :
    let check := CodeC10Readback.read codec (inputs "chip") CodeC10Scan.start
    check [(true,utf8 "ch"),(true,utf8 "op")] = true ∧
    check [(true,utf8 "ch"),(false,utf8 "op")] = false ∧
    check [(false,[]),(true,utf8 "chop")] = false ∧
    check [(true,utf8 "chop"),(false,[])] = false ∧
    check [(true,utf8 "ch"),(true,utf8 "ip")] = false := by
  decide +kernel

def capture (bad : Option Channel) (ch : Channel) :=
  [(true,utf8 "ch"), (decide (bad ≠ some ch),utf8 "op")]

theorem allChannels :
    let check := CodeC10Readback.channels codec (inputs "chip")
    check (capture none) = true ∧
    check (capture (some .publication)) = false ∧
    check (capture (some .frame)) = false ∧
    check (capture (some .combined)) = false ∧
    check (fun ch => if ch = .combined then [(true,utf8 "ch"), (true,utf8 "ip")]
                     else capture none ch) = false := by
  decide +kernel

-- A fresh decoder sees a backslash if it stops before the final n.
-- The complete stream contains neither a literal nor a decoded match.
def cutFiles := [(true,utf8 "\\u0"),(true,utf8 "061"),(true,utf8 "\\n")]

theorem properPrefixes :
    let check := CodeC10Prefixes.read codec (inputs "a\\") CodeC10Scan.start
    CodeC10Readback.read codec (inputs "a\\") CodeC10Scan.start cutFiles = true ∧
    check cutFiles = false ∧
    check [(true,utf8 "\\u0061\\n")] = false ∧
    check [(true,utf8 "\\u0061"),(true,[]),(true,utf8 "\\"),(true,utf8 "n")] = false ∧
    check [(true,utf8 "\\u0061X\\n")] = true ∧
    check [(true,utf8 "\\u0061"),(false,[])] = false ∧
    check [(false,[])] = false ∧
    check [] = true := by decide +kernel

theorem surrogateCut :
    let check := CodeC10Prefixes.read codec (inputs "a\\uD83D\\uDe0") CodeC10Scan.start
    check [(true,utf8 "\\u0061\\uD83D"),(true,utf8 "\\uDe00")] = false ∧
    check [(true,utf8 "\\u0062\\uD83D"),(true,utf8 "\\uDe00")] = true := by decide +kernel

theorem protectedChannels (p : SignerTimeline.Population) :
    let test := CodeC10Prefixes.approve codec (inputs "a\\") (p := p) [] [] ["a\\"]
    test (capture none) = true ∧
    test (capture (some .frame)) = false ∧
    test (fun ch => if ch = .frame then cutFiles else capture none ch) = false ∧
    test (fun ch => if ch = .combined then cutFiles else capture none ch) = false ∧
    test (fun ch => if ch = .publication then cutFiles else capture none ch) = false := by
  simp only [CodeC10Prefixes.approve,PrivateCoverage.ready,List.all_nil]
  decide +kernel

theorem cursor :
    CodeC10Needles.width codec (inputs "chip") = 3 ∧
    CodeC10Needles.width codec (inputs "😀") = 3 ∧
    CodeC10Needles.width codec (inputs "x") = 0 ∧
    (CodeC10Scan.advance codec (inputs "chip") CodeC10Scan.start (utf8 "longc\\u00")).map
      (fun s => (s.count,s.raw,s.plain,s.pending)) =
      some (9,utf8 "u00",utf8 "ngc",utf8 "\\u00") ∧
    (CodeC10Scan.advance codec (inputs "A")
      {CodeC10Scan.start with count := ClientEcho.Projection.maximum} [32]).isNone := by
  decide +kernel
"""
        check_bundle(source + theorem_audit(("criterion", "independent", "crossings", "escape", "pair",
                                            "boundaries", "interrupted", "allChannels", "cursor",
                                            "properPrefixes", "surrogateCut", "protectedChannels")),
                     ROOT / "formal")
