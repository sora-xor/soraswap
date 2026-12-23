# SPDX-License-Identifier: Apache-2.0
"""Lean kernel checks for ordered byte selections across C10 host outputs."""
import unittest

from lean_test_support import build_lean_modules
from test_c10_host_batch import EFFECTS, ROOT, check_bundle, theorem_audit


class HostCapture(unittest.TestCase):
    def test_mixed_reads(self):
        build_lean_modules("SoraSwap.CodeC10HostCapture")
        source = "import SoraSwap.CodeC10HostCapture\n" + EFFECTS + r"""
open CodeC10HostCapture
open CodeC10Slices (captured Safe safeOfScan)
open ClientEcho (utf8)
set_option maxHeartbeats 8000000

def people : SignerTimeline.Population :=
  ⟨id,fun i => ⟨List.replicate 32 (UInt8.ofNat i),by simp⟩,
    fun _ => ⟨List.replicate 32 0,by simp⟩,fun _ => id,fun _ _ => [],fun _ _ _ => none⟩
def codec : ResponseTokens.Codecs := ⟨id,id,id⟩
def inputs (t : String) : ClientEcho.Credentials := ⟨none,none,[t]⟩
def names : CodePublicFrame.Names 3 :=
  ⟨fun _ => "unit",fun i => if i = 0 then "Ada" else "Bo"⟩
def packets := CodeC10Privacy.projected names operations [["SALE","29","1","pool"],[],[""],[]]
def tr : Trace 3 := ⟨packets,finalState.queued.items,[9,5,7,3]⟩

-- Synthetic observer rendering. The transfer uses the sender's authority.
def label : Instruction 3 → String
  | .register .. => "sale"
  | .mint .. => "mint"
  | .move .. => "move"
  | .burn .. => "burn"
  | _ => "other"
def enc : Codec 3 :=
  ⟨fun e => some (utf8 (label e.instruction ++ "@" ++ toString e.origin.authority)),
    fun g => some (utf8 ("q" ++ toString g))⟩
def permit (t : String) (wire : Codec 3) :=
  approve codec (inputs t) (p := people) [] [] [t] wire tr
def files (xs : List String) := xs.map fun s => (true,utf8 s)

theorem assembled :
    attemptBatch priced (some fresh) = some (finalState,tr.gas) ∧
    CodeC10HostPrivacy.describe [activeStamp,activeStamp,txStamp,activeStamp]
      operations ["pool"] = tr.rows ∧
    source enc tr (.queued 1) = some (utf8 "mint@91") ∧
    source enc tr (.queued 2) = some (utf8 "move@8") ∧
    source enc tr (.price 2) = some (utf8 "q7") := by decide +kernel

-- The publication skips the registration metadata. Select the mint
-- recipient, the transfer authority and the transfer gas quote.
def lead : List Slice := [⟨.calls .publication,8,3⟩,⟨.queued 2,5,1⟩]
def tailQuote : List Slice := [⟨.price 2,1,1⟩]
def joined := lead ++ tailQuote
def safeOrder := lead ++ [⟨.price 1,1,1⟩]

theorem mixed :
    permit "Ada87" enc lead (files ["Ada8"]) = true ∧
    permit "Ada87" enc tailQuote (files ["7"]) = true ∧
    select enc tr joined = some (utf8 "Ada87") ∧
    permit "Ada87" enc joined (files ["A","da8","7"]) = false ∧
    permit "Ada87" enc joined (files ["Ada87"]) = false ∧
    permit "other" enc joined (files ["A","da8","7"]) = true := by decide +kernel

-- Escape decoding also spans all three sources and the read boundaries.
def escaped : Codec 3 := ⟨fun _ => some (utf8 "\\u0"),fun _ => some (utf8 "04")⟩
def pieces : List Slice := [⟨.queued 0,0,3⟩,⟨.price 2,0,2⟩,⟨.calls .frame,10,1⟩]
theorem escape :
    select escaped tr pieces = some (utf8 "\\u0041") ∧
    OutputEscapes.decode (utf8 "\\u0041") = utf8 "A" ∧
    permit "A" escaped pieces (files ["\\","u00","41"]) = false ∧
    permit "B" escaped pieces (files ["\\","u00","41"]) = true := by decide +kernel

def parts := files ["Ad","","a8","5"]
theorem accepted : permit "Ada87" enc safeOrder parts = true := by decide +kernel

theorem exactAuthorization :
    select enc tr safeOrder = some (captured parts) ∧ (∀ r ∈ parts, r.1 = true) ∧
    (captured parts).length = (safeOrder.map Slice.count).sum ∧
    (∀ a ∈ safeOrder, ∃ bytes, source enc tr a.channel = some bytes ∧
      a.offset + a.count ≤ bytes.length) ∧
    ∀ bs, List.IsPrefix bs (captured parts) → Safe codec (p := people) [] [] ["Ada87"] bs := by
  obtain ⟨hit,ok,scans⟩ := CodeC10HostCapture.approval.mp accepted
  exact ⟨hit,ok,(lengths hit).1,(lengths hit).2,fun bs cut => safeOfScan (scans bs cut)⟩

theorem exactRead :
    permit "Ada87" enc safeOrder (files ["Ada85"]) = true ∧
    permit "Ada87" enc safeOrder.reverse (files ["58Ada"]) = true ∧
    permit "Ada87" enc safeOrder.reverse parts = false ∧
    permit "Ada87" enc safeOrder (files ["Ada8"]) = false ∧
    permit "Ada87" enc safeOrder (files ["Ada855"]) = false ∧
    permit "Ada87" enc safeOrder [(true,utf8 "Ada8"),(false,utf8 "5")] = false ∧
    permit "Ada87" enc safeOrder (parts ++ [(false,[])]) = false ∧
    approve codec (inputs "other") (p := people) [] [] ["Ada87"] enc tr safeOrder parts =
      false := by decide +kernel

def noRow : Codec 3 := {enc with row := fun _ => none}
def noQuote : Codec 3 := {enc with quote := fun _ => none}
theorem missing :
    select noRow tr safeOrder = none ∧ select noQuote tr safeOrder = none ∧
    permit "Ada87" noRow safeOrder parts = false ∧
    permit "Ada87" noQuote safeOrder parts = false ∧
    permit "Ada87" noQuote lead (files ["Ada8"]) = true ∧
    permit "Ada87" noRow tailQuote (files ["7"]) = true := by decide +kernel

theorem bounds :
    permit "Ada87" enc [⟨.queued 2,6,0⟩,⟨.price 2,2,0⟩] [] = true ∧
    permit "Ada87" enc [⟨.queued 4,0,0⟩] [] = false ∧
    permit "Ada87" enc [⟨.price 4,0,0⟩] [] = false ∧
    select enc tr [⟨.queued 2,5,2⟩] = none ∧
    select enc tr (lead ++ [⟨.price 2,1,2⟩]) = none ∧
    permit "other" enc (lead ++ [⟨.price 2,1,2⟩]) (files ["Ada87"]) = false := by
  decide +kernel
"""
        names = ("assembled", "mixed", "escape", "accepted", "exactAuthorization",
                 "exactRead", "missing", "bounds")
        check_bundle(source + theorem_audit(names), ROOT / "formal")
