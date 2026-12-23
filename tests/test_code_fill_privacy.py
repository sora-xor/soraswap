# SPDX-License-Identifier: Apache-2.0
"""Kernel checks for synthetic payment fields and relative fill diagnostics."""
import unittest

from lean_test_support import build_lean_modules
from test_code_pool_privacy import MODEL, ROOT, check_bundle

PROBE = "import SoraSwap.CodeFillProtection\n" + MODEL + """
open CodeFillProtection (offsets diagnostic)
open ClientEcho (utf8)

def trade : CodeBinWalk.Trace :=
  ⟨[7,8],⟨0,278 * 10^28,297 * 10^28,3 * 10^28⟩,
   [⟨7,199 * 10^28,10 * 10^28,10^28⟩,⟨8,278 * 10^28,221 * 10^28,2 * 10^28⟩]⟩

def fields := chunks names "unit" true ops trade.changes trade.plan.output
def message (tail : String) : Chunks :=
  [(true,utf8 "head")] ++ fields ++ (diagnostic trade ++ [(true,utf8 tail)])
def sends := [SignerTimeline.Event.send (p := people) 0 (.browser BrowserExample.delivery)]
def review (c : ClientEcho.Credentials) (tokens : List String) (files : Chunks) :=
  PrivateCoverage.scan ⟨id,id,id⟩ c sends [] tokens files
def bytesOf (files : Chunks) := (files.map Prod.snd).flatten
def splitToken (token : String) :=
  let files := message "tail"
  let creds := grant [token]
  PrivateCoverage.ready ⟨id,id,id⟩ creds sends [] [token] &&
    !(files.any fun c => decide (List.IsInfix (utf8 token) c.2)) &&
    decide (List.IsInfix (utf8 token) (bytesOf files)) &&
    !review creds [token] files
"""


class FillPrivacyTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeBinExample", "SoraSwap.CodeFillRelease", "SoraSwap.CodePoolDisclosure",
                           "SoraSwap.PermitFunding")

    def test_trades_without_signer_data(self):
        check_bundle("import SoraSwap.CodeFillPublic\nimport SoraSwap.CodeBinExample\n" + PROBE + """
def tradeNames : CodePublicFrame.Names 3 :=
  ⟨fun a => if a = 10 then "a" else "b",fun i => toString i.val⟩
def selection (p : SwapExecution.Pool) (via : Bool) : CodeFillPublic.Trade :=
  ⟨3,⟨p,fun b => if b then 10 else 11,by decide,1,2⟩,via,0,300,tradeNames,"unit"⟩

example : (selection CodeBinExample.pool false).ops =
    ([⟨10,.transfer 0 1 300⟩,⟨11,.transfer 1 0 278⟩] : List (Ledger.Op 3)) := by rfl
example : (selection CodeBinExample.limited false).ops =
    ([⟨10,.transfer 0 1 230⟩,⟨11,.transfer 1 0 215⟩] : List (Ledger.Op 3)) := by rfl
example : (selection CodeBinExample.pool true).ops =
    ([⟨10,.transfer 0 2 300⟩,⟨10,.transfer 2 1 300⟩,
     ⟨11,.transfer 1 2 278⟩,⟨11,.transfer 2 0 278⟩] : List (Ledger.Op 3)) := by rfl
""", ROOT / "formal")

    def test_two_passing_receipts_can_fail_when_joined(self):
        check_bundle(PROBE + """
def receipt := fields ++ diagnostic trade
def token := "6472-7199"
example : review (grant [token]) [token] receipt = true := by decide +kernel
example : List.IsInfix (utf8 token) (bytesOf (receipt ++ receipt)) := by decide +kernel
example : review (grant [token]) [token] (receipt ++ receipt) = false := by decide +kernel
""", ROOT / "formal")

    def test_batch_decisions_and_participants(self):
        check_bundle("import SoraSwap.CodeFillRelease\n" + PROBE + """
open CodeFillBatch (Payment release)
open CodeFillRelease (publish)
example : release [] (message "head") (message "tail") = none := by rfl
example (a b : Payment) (word : String)
    (privateInput : ClientEcho.Covered b.codecs b.creds word) :
    release [a,b] [(true,utf8 word)] [] = none := by
  apply CodeFillRelease.veto (a := b) (by simp) privateInput
  refine ⟨_,List.mem_cons_self ..,[],bytesOf (publish ([a,b].map CodeFillRelease.trade) [] []),?_⟩
  simp [publish,bytesOf]

example (a b : Payment) (same : CodeFillRelease.trade a = CodeFillRelease.trade b)
    (files other : Chunks)
    (left : release [a] [] [] = some files) (right : release [b] [] [] = some other) :
    files = other ∧ CodeFillBatch.Protected a (bytesOf files) ∧
      CodeFillBatch.Protected b (bytesOf files) := by
  obtain ⟨eq,_,secure⟩ := CodeFillRelease.agreed (by simp [same]) left right
  exact ⟨eq,secure _ (by simp),secure _ (by simp)⟩
""", ROOT / "formal")

    def test_relative_diagnostics_and_relocation(self):
        check_bundle(PROBE + """
-- Visits without published changes do not contribute any offsets.
example : diagnostic {trade with changes := []} = [] ∧
    diagnostic {trade with visits := [7,8,9]} = offsets [16,24,32,40,48,56,64,72] ∧
    bytesOf (diagnostic trade) = utf8 "1624324048566472" := by decide +kernel

def address (a : Privacy.Secrets) (_ : CodeBinWalk.Trace) :=
  if a.privateKey.isEmpty then 8 else 2^64 - FillHeap.bytes
def memory (a : Privacy.Secrets) : FillHeap.Heap := fun _ => .quantity a.credentials.length
def scratch (a : Privacy.Secrets) : FillReader.Reg := fun _ => .raw a.privateKey.length

example {h : CodeRouteAttribution.History people 2} {s : CodeRouteAttribution.Source people 2}
    {x router : CodePolicy.Loaded} {host : CodeBinEval.Host} {u z : SwapHistory.State 2}
    {t : CodeBinWalk.Trace} {rows : List CodeBinTranscript.Row} {e : CodeQuoteEval.Inputs}
    (ok : CodePoolBundle.Checked x) (paid : CodePoolSettlement.Result x router host h s u z t rows)
    (snap : CodePoolExecution.Snapshot (CodePoolSettlement.venue h s) e
      (CodePoolApproval.caller (CodePoolSettlement.venue h s) s.route s.amounts)) :
    CodeFillProtection.output x h s u e (fun _ => 8) (fun _ => .quantity 0)
      (fun _ => .raw 0) names "unit" [] [] =
    CodeFillProtection.output x h s u e (fun _ => 2^64 - FillHeap.bytes) (fun _ => .quantity 4)
      (fun _ => .raw 3) names "unit" [] [] := by
  have region : ∀ a, FillHeap.Allocated (address a t) := by
    intro a
    unfold address
    split <;> unfold FillHeap.Allocated <;> decide +kernel
  exact CodeFillProtection.independent ok paid (fun _ => e) address memory scratch
    (fun _ => snap) region names "unit" [] [] ⟨"",""⟩ ⟨"abc","test"⟩
""", ROOT / "formal")

    def test_crossing_financial_and_diagnostic_boundaries(self):
        check_bundle(PROBE + """
-- Reserve to fee to next physical key, then fee to transfer and scope to returned amount.
example : splitToken "101-8" = true := by decide +kernel
example : splitToken "2212alice" = true := by decide +kernel
example : splitToken "300unitvault" = true := by decide +kernel
-- The result and the first offsets must be scanned as a single stream.
example : splitToken "unit27816" = true := by decide +kernel
example : splitToken "2781624" = true := by decide +kernel
example : splitToken "2432" = true := by decide +kernel
example : splitToken "4048" = true := by decide +kernel
example : splitToken "6472tail" = true := by decide +kernel
""", ROOT / "formal")

    def test_scanning_decoded_diagnostic_bytes(self):
        check_bundle(PROBE + r"""
def escaped := message "\\u0041tail"
example : ¬ List.IsInfix (utf8 "72Atail") (bytesOf escaped) := by decide +kernel
example : List.IsInfix (utf8 "72Atail") (OutputEscapes.decode (bytesOf escaped)) := by
  decide +kernel
example : review (grant []) [] escaped = true := by decide +kernel
example : review (grant ["72Atail"]) ["72Atail"] escaped = false := by decide +kernel
-- A missing diagnostic chunk cannot be treated as a successful, empty read.
example : review (grant []) [] (fields ++ [(false,[])] ++ diagnostic trade) = false := by
  decide +kernel
""", ROOT / "formal")

    def test_active_and_idle_signer_coverage(self):
        check_bundle(PROBE + """
def idleScan (c : ClientEcho.Credentials) :=
  PrivateCoverage.scan (p := people) ⟨id,id,id⟩ c [] [0] [] (message "tail")
example : review (grant ["private"]) ["private"] (message "tail") = true := by decide +kernel
example : review ⟨none,none,[]⟩ [] (message "tail") = false := by decide +kernel
example : review (grant []) ["private"] (message "tail") = false := by decide +kernel
example : idleScan (grant []) = true ∧ idleScan ⟨none,none,[]⟩ = false := by decide +kernel

-- Use only the synthetic profile. Neither half contains its whole encoded key.
def leaked := message "tail" ++ [(true,(utf8 key).take 12),(true,(utf8 key).drop 12)]
example : leaked.any (fun c => decide (List.IsInfix (utf8 key) c.2)) = false := by decide +kernel
example : review (grant []) [] leaked = false := by decide +kernel
""", ROOT / "formal")
