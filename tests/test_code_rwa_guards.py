# SPDX-License-Identifier: Apache-2.0
"""Kernel checks of concrete RWA comparison operands and reached host lookups."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeRwaHost
open SoraSwap
open CodeRwaMachine (Event Cell comparison)
open CodeRwaSpec (spec market ticket)
open CodeRwaGuards (concrete numeric number issuance)
open CodeRwaSelect (Encoding select)
open CodeRwaPresence (inputs conforms matchesHost available choice current)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def cfg : Redemption.Config 3 := ⟨2,1,10,20,1⟩
def base := 10^28
def price := 3 * base / 2
def z : Encoding := ⟨none,none⟩
def full : Encoding := ⟨some 28,some 7200⟩
def coarse : Encoding := ⟨some 27,some 7200⟩
def grant : Ledger.Admit 3 := fun _ _ => true
def till : Ledger.State 3 :=
  ⟨fun _ => .closed,fun a => if a = 10 then 20 else 0,
    fun a i => if a = 10 ∧ i = 0 then 20 else 0⟩
def initial : Redemption.State 3 4 := Redemption.Projection.initial till price 20
def live := (Redemption.Projection.execute cfg grant initial 0 7 (.request 2 5 0)).getD initial
"""


class RwaGuardTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeRwaHost")

    def test_replies_distinguish_paths_with_equal_rounded_payouts(self):
        check_bundle(MODEL + """
open CodeRwaDeterminism (Consistent diverge)
open CodeRwaHost (host)
def d : CodeRwaDirectory.Directory 3 4 2 :=
  (CodeRwaDirectory.issue (CodeRwaDirectory.empty till 1) 0 2 10 20 1 price 20).getD
    (CodeRwaDirectory.empty till 1)
def p := CodeRwaMachine.Path.request (.ok false false)
def q := CodeRwaMachine.Path.request (.ok true true)
def noAsset := CodeRwaMachine.Path.request .noDefinition
def ask := host z d 0 0 7 (.request 2 5 0)
-- Explicit defaults and absent defaults yield the same amount. Their
-- definition replies differ, as does the reply for a missing asset.
example : CodeRwaSelect.unit z = CodeRwaSelect.unit full ∧
    diverge p q (spec p).log (spec q).log = true ∧
    diverge p noAsset (spec p).log (spec noAsset).log = true := by decide +kernel
example {x} (ok : CodeRwaImage.Checked x) (valid : CodeRwaDirectory.Valid d) :
    Consistent ask p (spec p).log ∧ ¬ Consistent ask q (spec q).log ∧
    ¬ Consistent ask noAsset (spec noAsset).log := by
  refine ⟨(CodeRwaHost.selected valid z 0 0 7 (.request 2 5 0)).2,?_,?_⟩
  · intro wrong
    have eq := (CodeRwaHost.determined ok valid z 0 0 7 (.request 2 5 0)).mp
      ⟨rfl,CodeRwaTrace.image ok q,wrong⟩
    exact (by decide +kernel : q ≠ p) eq.1
  · intro wrong
    have eq := (CodeRwaHost.determined ok valid z 0 0 7 (.request 2 5 0)).mp
      ⟨rfl,CodeRwaTrace.image ok noAsset,wrong⟩
    exact (by decide +kernel : noAsset ≠ p) eq.1
""", ROOT / "formal")

    def test_issuance_status_and_report_limits(self):
        check_bundle(MODEL + """
example : issuance price 0 0x1012b .price (.lit 22) = some true ∧
    issuance price 0 0x1014e .total (.lit 23) = some false ∧
    issuance price 0 0x1014e .qty (.lit 23) = none ∧ numeric 0xffff 1 1 = none := by decide +kernel
example : ∃ b, comparison (.issue .supply) 0x1014e .total (.lit 23) = some b ∧
    issuance price 0 0x1014e .total (.lit 23) = some b :=
  CodeRwaGuards.issued (taken := false) (price := price) (total := 0) (by decide +kernel)
example : conforms ⟨true,false,false,false⟩ (.issue .taken) = true :=
  CodeRwaPresence.issued true 0 0
example : .test 0x1012b .price (.lit 22) ∉ (spec (.issue .taken)).log := by decide +kernel
example : concrete z cfg live 2 8 (.report price 5 3) 0x1014f .total (.field 18) = some true ∧
    concrete z cfg live 2 8 (.report price 4 3) 0x1014f .total (.field 18) = some false ∧
    concrete z cfg live 2 8 (.report price 5 4) 0x1010d .status (.lit 19) = some false ∧
    concrete z cfg live 2 8 (.window 1000000) 0x1010d .period (.lit 47) = some true ∧
    concrete z cfg live 2 8 (.window 1000001) 0x1010d .period (.lit 47) = some false ∧
    concrete z cfg live 2 8 (.window 1) 0x1012b .price (.lit 22) = none := by decide +kernel
""", ROOT / "formal")

    def test_optional_precision_rounding_and_available_supply(self):
        check_bundle(MODEL + """
def payout (e : Encoding) (q : Nat) (precision : Cell) :=
  number e cfg initial 0 7 (.request 2 q 0) (.payout precision)
example : payout z 5 (.lit 45) = some 7 ∧ payout full 5 .scale = some 7 ∧
    payout z 5 .scale = none ∧ payout full 5 (.lit 45) = none ∧
    payout coarse 6 .scale = some 0 ∧ payout coarse 7 .scale = some 10 ∧
    payout coarse 13 .scale = some 10 ∧ payout coarse 14 .scale = some 20 := by decide +kernel
def wide := {cfg with tick := 10}
example : CodeRwaSelect.floorQuote (CodeRwaSelect.unit coarse) 13 price =
    Redemption.Projection.quote wide 13 price :=
  CodeRwaSelect.exact_quote (z := coarse) (c := wide) (s := initial) ⟨rfl,rfl⟩ 13
example : select coarse wide initial 0 7 (.request 2 6 0) = .request (.dust true) ∧
    select coarse wide initial 0 7 (.request 2 7 0) = .request (.ok true true) ∧
    concrete coarse wide initial 0 7 (.request 2 6 0) 0x1014e (.payout .scale) (.lit 23) =
      some false := by decide +kernel
example : comparison (.request (.dust true)) 0x1014e (.payout (.lit 45)) (.lit 23) = none ∧
    concrete z cfg live 0 8 (.request 1 15 0) 0x1014d .qty
      (.calc 0x10144 (.field 28) (.field 18)) = some true ∧
    concrete z cfg live 0 8 (.request 1 16 0) 0x1014d .qty
      (.calc 0x10144 (.field 28) (.field 18)) = some false := by decide +kernel
""", ROOT / "formal")

    def test_owner_deadline_and_guard_cutoff(self):
        check_bundle(MODEL + """
example : concrete z cfg live 0 9 (.cancel 2) 0x5f .authority (.field 13) = some true ∧
    concrete z cfg live 2 9 (.cancel 2) 0x5f .authority (.field 13) = some false ∧
    concrete z cfg live 0 9 (.cancel 3) 0x5f .authority (.field 13) = none ∧
    concrete z cfg live 0 9 (.settle 2) 0x5f .authority (.field 2) = some false ∧
    concrete z cfg live 2 7207 (.settle 2) 0x1010d .slot (.field 34) = some true ∧
    concrete z cfg live 2 7208 (.settle 2) 0x1010d .slot (.field 34) = some false :=
  by decide +kernel
example : ∃ b, comparison (.settle .expired) 0x1010d .slot (.field 34) = some b ∧
    concrete z cfg live 2 7208 (.settle 2) 0x1010d .slot (.field 34) = some b :=
  CodeRwaGuards.selected (z := z) (c := cfg) (s := live) (actor := 2) (slot := 7208)
    (op := .settle 2) (by decide +kernel)
-- The first failed guard prevents reaching later checks and their reads.
example : select z cfg live 0 7208 (.settle 2) = .settle .controller ∧
    Event.lookup (ticket 34) ∉ (spec (.settle .controller)).log ∧
    Event.test 0x1010d .slot (.field 34) ∉ (spec (.settle .controller)).log ∧
    Event.lookup (ticket 16) ∉ (spec (.settle .expired)).log ∧
    select z cfg live 0 9 (.request 2 0 0) = .request .duplicate ∧
    Event.test 0x1014e .qty (.lit 23) ∉ (spec (.request .duplicate)).log := by decide +kernel
""", ROOT / "formal")

    def test_presence_matches_only_reached_reads(self):
        check_bundle(MODEL + """
def fresh := inputs z true false
def running := inputs full true false
example : conforms fresh (.request (.ok false false)) = true ∧
    conforms fresh (.request (.ok false true)) = false ∧
    conforms fresh (.request (.ok true false)) = false ∧
    conforms running (.request (.ok true true)) = true ∧
    conforms running (.request .duplicate) = false ∧
    conforms (inputs z true true) (.request .duplicate) = true ∧
    conforms (inputs z false false) (.request .missing) = true ∧
    conforms (inputs full true false) (.settle .ok) = false := by decide +kernel
example : matchesHost running (.request (.ok true true)) (.lookup (market 46)) = true ∧
    matchesHost running (.request (.ok true true)) (.lookup (.key 46 (.encoded 3 .market))) = false ∧
    matchesHost running (.request (.ok true true)) (.lookup (market 90)) = false ∧
    matchesHost running (.request (.ok true true)) (.definition (.field 24)) = false ∧
    available (inputs full false true) 46 = false ∧ available (inputs z true true) 34 = true :=
  by decide +kernel
-- Rounding to zero stops before the optional settlement window is read.
example : conforms (inputs ⟨some 27,none⟩ true false) (.request (.dust true)) = true ∧
    conforms (inputs coarse true false) (.request (.dust true)) = true ∧
    Event.lookup (market 46) ∉ (spec (.request (.dust true))).log := by decide +kernel
def start : CodeRwaDirectory.Directory 3 4 2 := CodeRwaDirectory.empty till 1
def issued := (CodeRwaDirectory.issue start 0 2 10 20 1 price 20).getD start
theorem valid : CodeRwaDirectory.Valid issued := by
  have backed : Ledger.Backed till := by
    intro coin
    by_cases share : coin = 10 <;> simp [till,share] <;> decide +kernel
  exact CodeRwaDirectory.issue_valid (CodeRwaDirectory.initial backed 1)
    (k := 0) (actor := 2) (share := 10) (nav := 20) (tick := 1) (price := price) (total := 20) rfl
example {x} (ok : CodeRwaImage.Checked x) :
    ∃ i, CodeRwaMachine.target (market 46) = some i ∧
      (choice z issued 0 0 7 (.request 2 5 0)).present i =
        available (current z issued 0 (.request 2 5 0)) i := by
  have seen : CodeRwaShared.trace x.file z issued 0 0 7 (.request 2 5 0) =
      some (spec (.request (.ok false false))) := by
    unfold CodeRwaShared.trace
    rw [show issued.markets (CodeRwaDirectory.target issued 0 (.request 2 5 0)) =
      some ⟨2,10,20,1,price,20,0,1,7200⟩ by rfl]
    exact CodeRwaTrace.image ok _
  exact (CodeRwaPresence.observed ok valid seen).1 (market 46) (by decide +kernel)
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
